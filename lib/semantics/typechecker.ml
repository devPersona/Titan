open Ast
open Symbols


type ctx = {
  symbols:         Symbols.t;
  mutable file:       File.t;
  mutable ret:  Ast.t option;
  mutable decl:  Id.t option;
  mutable errors: Err.t list;
}

let map func list ctx = List.map (fun i -> func i ctx) list

let err_expr = TEEmpty, TUnknown

let is_err texpr =
  let e, t = err_expr in
  texpr.texpr = e && texpr.typ = t

let push_err_raw msg ctx = ctx.errors <- msg :: ctx.errors
let push_err msg span ctx = ctx.errors <- (Err.make_in msg (Loc.make ctx.file span) :: ctx.errors)
let push_err_ret msg span ctx = push_err msg span ctx; err_expr



let has_tid t =
  match t with
  | TID _ -> true
  | _     -> false
let get_tid t =
  match t with
  | TID (id, _) -> id
  | _           -> assert false
let rec get_t t =
  match t with
  | TTuple [x]   -> x
  | TTuple types -> TTuple (List.map get_t types)
  | TFunc (a, r) -> TFunc (get_t a, get_t r)
  | _            -> t
let get_tinfo_id id ctx =
  Hashtbl.find ctx.symbols.types id
let get_tinfo t = 
  get_tinfo_id (get_tid t)
let get_vinfo_id id ctx =
  Hashtbl.find ctx.symbols.vars id 



let rec string_of_t t ctx = 
  match t with
  | TID   (id, []) -> (get_tinfo_id id ctx).name
  | TID   (id, a ) -> (get_tinfo_id id ctx).name ^ "<" ^ String.concat ", " (map string_of_t (List.map snd a) ctx) ^ ">"
  | TTuple ts      -> "(" ^ String.concat ", " (map string_of_t ts ctx) ^ ")"
  | TFunc (p, r)   -> string_of_t p ctx ^ "->" ^ string_of_t r ctx
  | TUnit          -> "()"
  | TUnknown       -> "Unknown"
  | _              -> assert false



let to_conv e c t =
  match c with
  | ConvNone -> e
  | _        -> { e with texpr = TEConv (e, c); typ = t }



let typeof_lit l =
  match l with
  | LInt    _ -> Prim.int_t
  | LFloat  _ -> Prim.float_t
  | LBool   _ -> Prim.bool_t
  | LString _ -> Prim.string_t

let rec conv_type t1 t2 s ctx =
  let t1, t2 = get_t t1, get_t t2 in
  if t1 = t2 then Ok ConvNone else
  let err msg = Error (Err.make_in msg (Loc.make ctx.file s)) in
  let should_be() = err (Should_be (string_of_t t1 ctx, string_of_t t2 ctx)) in
  let of_impl impl from = Ok (match impl with ImplBuiltin -> ConvBuiltin | ImplMethod id -> if from then ConvStatic id else ConvMethod id) in
  let conv_type t1 t2 = conv_type t1 t2 s ctx in
  match t1, t2 with
  | TTuple ts1, TTuple ts2 when List.compare_lengths ts1 ts2 = 0 ->
    let convs = List.map2 conv_type ts1 ts2 in
    if List.exists (function Error _ -> true | _ -> false) convs then should_be() else
    let convs = convs |> List.map Result.get_ok in
    if List.for_all ((=) ConvNone) convs then Ok ConvNone else
    Ok (ConvTuple convs)
  | _, _ when has_tid t1 && has_tid t2 -> begin
    let t1_info = get_tinfo t1 ctx in
    let t2_info = get_tinfo t2 ctx in
    match Hashtbl.find_opt t1_info.from t2, Hashtbl.find_opt t2_info.to_ t1 with
    | Some _, Some _ -> err (Msg ("Ambiguous conversion from " ^ string_of_t t1 ctx ^ " to " ^ string_of_t t2 ctx))
    | None,   None   -> should_be()
    | Some i, None   -> of_impl i true
    | None,   Some i -> of_impl i false
  end
  | _, _ when has_tid t1 -> begin
    match Hashtbl.find_opt (get_tinfo t1 ctx).from t2 with
    | Some i -> of_impl i true
    | None   -> should_be()
  end
  | _, _ when has_tid t2 -> begin
    match Hashtbl.find_opt (get_tinfo t2 ctx).to_ t1 with
    | Some i -> of_impl i false
    | None   -> should_be()
   end
  | _ -> should_be()

let rec join_type t1 t2 s ctx =
  let t1, t2 = get_t t1, get_t t2 in
  if t1 = t2 then Ok (ConvNone, ConvNone, t1) else
  if t1 = TUnknown then Ok (ConvNone, ConvNone, t2) else
  if t2 = TUnknown then Ok (ConvNone, ConvNone, t1) else
  let ok c1 c2 t = Ok (c1, c2, t) in
  let err msg = Error (Err.make_in msg (Loc.make ctx.file s)) in
  let should_be() = err (Should_be (string_of_t t1 ctx, string_of_t t2 ctx)) in
  let of_impl impl from = match impl with ImplBuiltin -> ConvBuiltin | ImplMethod id -> if from then ConvStatic id else ConvMethod id in
  match t1, t2 with
  | _, _ when has_tid t1 && has_tid t2 ->
    let t1_info = get_tinfo t1 ctx in
    let t2_info = get_tinfo t2 ctx in
    let t1_from = Hashtbl.find_opt t1_info.from t2 in       (* t2 -> t1 *)
    let t1_to   = Hashtbl.find_opt t1_info.to_  t2 in       (* t1 -> t2 *)
    let t2_from = Hashtbl.find_opt t2_info.from t1 in       (* t1 -> t2 *)
    let t2_to   = Hashtbl.find_opt t2_info.to_  t1 in begin (* t2 -> t1 *)
    match t1_from, t1_to, t2_from, t2_to with
    | None,   None,   None,   None   -> should_be()
    | Some i, None,   None,   None   -> ok (of_impl i  true) ConvNone t1
    | None,   Some i, None,   None   -> ok (of_impl i false) ConvNone t2
    | None,   None,   Some i, None   -> ok ConvNone (of_impl i  true) t2
    | None,   None,   None,   Some i -> ok ConvNone (of_impl i false) t1
    | None,   Some _, Some _, None   -> err (Msg ("Ambiguous conversion from "    ^ string_of_t t1 ctx ^ " to "  ^ string_of_t t2 ctx))
    | Some _, None,   None,   Some _ -> err (Msg ("Ambiguous conversion from "    ^ string_of_t t2 ctx ^ " to "  ^ string_of_t t1 ctx))
    | _                              -> err (Msg ("Ambiguous conversion between " ^ string_of_t t1 ctx ^ " and " ^ string_of_t t2 ctx))
  end
  | _, _ when has_tid t1 ->
    let t1_info = get_tinfo t1 ctx in
    let t1_from = Hashtbl.find_opt t1_info.from t2 in       (* t2 -> t1 *)
    let t1_to   = Hashtbl.find_opt t1_info.to_  t2 in begin (* t1 -> t2 *)
    match t1_from, t1_to with
    | None,   None   -> should_be()
    | Some i, None   -> ok (of_impl i  true) ConvNone t1
    | None,   Some i -> ok (of_impl i false) ConvNone t2
    | Some _, Some _ -> err (Msg ("Ambiguous conversion between " ^ string_of_t t1 ctx ^ " and " ^ string_of_t t2 ctx))
  end
  | _, _ when has_tid t2 ->
    let t2_info = get_tinfo t2 ctx in
    let t2_from = Hashtbl.find_opt t2_info.from t1 in       (* t2 -> t1 *)
    let t2_to   = Hashtbl.find_opt t2_info.to_  t1 in begin (* t1 -> t2 *)
    match t2_from, t2_to with
    | None,   None   -> should_be()
    | Some i, None   -> ok (of_impl i  true) ConvNone t2
    | None,   Some i -> ok (of_impl i false) ConvNone t1
    | Some _, Some _ -> err (Msg ("Ambiguous conversion between " ^ string_of_t t1 ctx ^ " and " ^ string_of_t t2 ctx))
  end
  | TTuple ts1, TTuple ts2 when List.compare_lengths ts1 ts2 = 0 ->
    let res = List.map2 (fun t1 t2 -> join_type t1 t2 s ctx) ts1 ts2 in
    if List.exists (function Error _ -> true | _ -> false) res then should_be() else
    let clean = List.map Result.get_ok res in 
    let res1  = List.map (fun (c, _, _) -> c) clean in
    let res2  = List.map (fun (_, c, _) -> c) clean in
    let ts    = List.map (fun (_, _, t) -> t) clean in
    let res1  = if List.for_all ((=)ConvNone) res1 then ConvNone else ConvTuple res1 in
    let res2  = if List.for_all ((=)ConvNone) res2 then ConvNone else ConvTuple res2 in
    ok res1 res2 (TTuple ts)
  | _ -> should_be()



let rec is_lvalue e =
  match e.texpr with
  | TETuple [x]      -> is_lvalue x
  | TEID _           -> true
  | TELUnOp (Mul, _) -> true
  | TEIndex _        -> true
  | _                -> false


let bind_generics args_map args =
  let fold acc (id, t) = 
    match t with
    | TID (i, []) when i = id -> ((i, List.assoc id args_map) :: acc)
    | _ -> acc
  in
  args |> List.fold_left fold [] |> List.rev

let bind_generic_types args_map t ctx =
  let rec bind t =
    match t with
    | TID (id, []) when (get_tinfo_id id ctx).kind = TKParam
                     -> bind_generics args_map [(id, TID (id, []))] |> List.hd |> snd
    | TID (id, [])   -> t
    | TID (id, args) -> TID (id, bind_generics args_map args)
    | TTuple types   -> TTuple (List.map bind types)
    | TFunc (a, r)   -> TFunc (bind a, bind r)
    | _              -> assert false
  in bind t

let bind_generic_types_opt t1 t2 ctx =
  if not (has_tid t1) then t2 else
  match t1 with
  | TID (_, []) -> t2
  | TID (_, a ) -> bind_generic_types a t2 ctx
  | _           -> assert false

let bind_generic_types_many ts t ctx =
  let fold acc t = 
    if not (has_tid t) then acc else
    match t with
    | TID (_, []) -> acc
    | TID (_, a ) -> a :: acc
    | _           -> acc
  in 
  match List.fold_left fold [] ts with
  | [] -> t
  | args_map -> bind_generic_types (args_map |> List.rev |> List.flatten) t ctx


let rec typecheck_expr (e:expr) ctx =
  let s = e.span in
  let texpr, typ = 
    match e.expr with
    | EEmpty               -> TEEmpty, TUnit
    | ELit     l           -> TELit l, typeof_lit l
    | EID      id          -> typecheck_var   e id       ctx
    | EBinOp  (e1, op, e2) -> typecheck_binop e e1 op e2 ctx
    | ELUnOp  (    op, e ) -> typecheck_lunop      op e  ctx
    | ERUnOp  (e1, op    ) -> typecheck_runop   e  op    ctx
    | EIf     (c,  t,  e ) -> typecheck_if c t e         ctx
    | ETuple   exprs       -> typecheck_tuple exprs      ctx
    | ECall   (t, a)       -> typecheck_call  t a         ctx
    | EIndex  (t, i)       -> typecheck_index t i        ctx
    | EDeclID (id, t, v)   -> typecheck_decl s id t v    ctx
    | ELambda (p, t,  b)   -> typecheck_lambda p  t b    ctx
    | EBlock  stmts        -> typecheck_block  stmts     ctx
    | EReturn r            -> typecheck_ret    r e.span  ctx
    | EType   t            -> TEType t, TUnit
    | _                    -> assert false
  in { texpr; typ; span = s }

and typecheck_var e id ctx =
  match ctx.decl with
  | Some i when i = id -> push_err_ret (Msg "Variable used recursively without type hint") e.span ctx
  | _                  -> TEID id, (get_vinfo_id id ctx).typ

and typecheck_binop e e1 op e2 ctx =
  let e1 = typecheck_expr e1 ctx in
  let e2 = typecheck_expr e2 ctx in
  if e1.typ = Prim.void_t then push_err_ret (Msg "Void in operation") e1.span ctx else
  if e2.typ = Prim.void_t then push_err_ret (Msg "Void in operation") e2.span ctx else
  if is_err e1 || is_err e2 then err_expr else
  if e1.typ = TUnknown then push_err_ret (Msg "Cannot infer type") e1.span ctx else
  if e2.typ = TUnknown then push_err_ret (Msg "Cannot infer type") e2.span ctx else
  let invalid() = push_err_ret (Msg ("Operator '" ^ Token.string_of_op op ^ "' does not apply to " ^ string_of_t e1.typ ctx ^ " and " ^ string_of_t e2.typ ctx)) e.span ctx in
  match op with
  | Asg -> typecheck_asg e1 op e2 ctx
  | _   ->
    if not (has_tid e1.typ) then invalid() else
    let t_info = get_tinfo e1.typ ctx in
    let fallback t = 
      match Hashtbl.find_opt t_info.ops (op, t) with
      | None   -> invalid()
      | Some o ->
        match o.impl with
        | ImplBuiltin   -> TEBinOp (e1, op, e2), bind_generic_types_many [e1.typ; e2.typ] o.res ctx
        | ImplMethod id -> assert false
    in
    match e1.typ, e2.typ with
    | TID (id1, as1), TID (id2, as2)
    when let l1, l2 = List.length as1, List.length as2 in l1 > 0 && l2 > 0 -> begin (* TODO: expand this shi *)
      match as1, as2 with
      | [tid1, t1], [tid2, t2] when tid1 = tid2 && t1 = t2 -> fallback (TID (id2, [tid2, TID (tid2, [])]))
      | _ -> fallback e2.typ
    end
    | _ -> fallback e2.typ

and typecheck_asg e1 op e2 ctx =
  if not (is_lvalue e1) then push_err_ret (Msg "Expression must be a modifiable value") e1.span ctx else
  match conv_type e1.typ e2.typ e2.span ctx with
  | Error msg -> push_err_raw msg ctx; err_expr
  | Ok    c   -> TEBinOp (e1, op, to_conv e2 c e1.typ), e1.typ

and typecheck_lunop op e ctx =
  match op with
  | BAnd -> typecheck_addr e ctx
  | _    ->
    let e = typecheck_expr e ctx in
    if e.typ = Prim.void_t then push_err_ret (Msg "Void in operation") e.span ctx else
    if is_err e then err_expr else
    let invalid() = push_err_ret (Msg ("Operator '" ^ Token.string_of_op op ^ "' does not apply to " ^ string_of_t e.typ ctx)) e.span ctx in
    if not (has_tid e.typ) then invalid() else
    let t_info = get_tinfo e.typ ctx in
    match Hashtbl.find_opt t_info.ops (op, TUnit) with
    | None   -> invalid()
    | Some o ->
      match o.impl with
      | ImplMethod id -> assert false
      | ImplBuiltin   -> TELUnOp (op, e), bind_generic_types_opt e.typ o.res ctx

and typecheck_addr e ctx =
  let e = typecheck_expr e ctx in
  if e.typ = Prim.void_t then push_err_ret (Msg "Cannot get address of void") e.span ctx else
  if not (is_lvalue e) then push_err_ret (Msg "Expression must be an lvalue") e.span ctx else
  let t =
    if not (has_tid e.typ) then Prim.ptr_t e.typ else
    match Hashtbl.find_opt (get_tinfo e.typ ctx).ops (BAnd, TUnit) with
    | None   -> Prim.ptr_t e.typ
    | Some e ->
      match e.impl with
      | ImplMethod id -> assert false
      | ImplBuiltin   -> e.res
  in TELUnOp (BAnd, e), t
  

and typecheck_runop e op ctx =
  assert false
  

and typecheck_if c t e ctx =
  let con = typecheck_expr c ctx in
  let tru = typecheck_expr t ctx in
  let els = typecheck_expr e ctx in
  if is_err con || is_err tru || is_err els then err_expr else
  let t1 = if tru.typ = TUnit then Prim.void_t else tru.typ in
  let t2 = if els.typ = TUnit then Prim.void_t else els.typ in
  match conv_type Prim.bool_t con.typ c.span ctx with
  | Error msg -> push_err_raw msg ctx; err_expr
  | Ok    c   ->
    let con = to_conv con c Prim.bool_t in
    if els.texpr = TEEmpty then TEIf (con, tru, els), Prim.void_t else
    match join_type t1 t2 e.span ctx with
    | Ok (c1, c2, t) -> TEIf (con, to_conv tru c1 t, to_conv els c2 t), t
    | Error msg      -> ctx.errors <- msg :: ctx.errors; err_expr


and typecheck_tuple exprs ctx =
  match exprs with
  | [x] ->
    let e = typecheck_expr x ctx in if is_err e then err_expr else TETuple [e], e.typ
  | _   ->
    let exprs = map typecheck_expr exprs ctx in
    if List.exists is_err exprs then err_expr else TETuple exprs, TTuple (List.map (fun (e:texpr) -> e.typ) exprs)

and typecheck_call t a ctx =
  let t = typecheck_expr t ctx in
  if is_err t then err_expr else
  match t.typ with
    | TFunc (p, r) ->
      let a = typecheck_expr a ctx in begin
      if is_err a then err_expr else
      match conv_type p a.typ a.span ctx with (* TODO: unpack tuples for better error span *)
      | Error msg -> push_err_raw msg ctx; err_expr
      | Ok    c   -> TECall (t, to_conv a c p), r
    end
    | _ -> push_err_ret (Msg (string_of_t t.typ ctx ^ " cannot be called")) t.span ctx

and typecheck_index t i ctx =
  let t = typecheck_expr t ctx in
  if not (has_tid t.typ) then push_err_ret (Msg (string_of_t t.typ ctx ^ " cannot be indexed")) t.span ctx else
  let i = map typecheck_expr i ctx in if List.exists is_err i then err_expr else
  let ts = (List.map (fun (e:texpr) -> e.typ) i) in
  let info = get_tinfo t.typ ctx in
  match Hashtbl.find_opt info.index ts with
  | None   -> push_err_ret (Msg (string_of_t t.typ ctx ^ " cannot be indexed" ^ if Hashtbl.length info.index = 0 then "" else (" with " ^ if List.length ts = 0 then "()" else String.concat ", " (map string_of_t ts ctx)))) t.span ctx
  | Some e ->
    match e.impl with
    | ImplMethod id -> assert false
    | ImplBuiltin   -> TEIndex (t, i), bind_generic_types_opt t.typ e.res ctx

  

and typecheck_decl span id t v ctx =
  let var_info = get_vinfo_id id ctx in
  if var_info.attrs.getter <> Id.none then typecheck_getter span var_info t v ctx else
  if  t = TUnknown && v.expr = EEmpty then push_err_ret (Msg ("Missing type hint for global variable '" ^ var_info.name ^ "'")) span ctx else
  if v.expr = EEmpty then TEDeclID (id, t, { texpr = TEEmpty; typ = t; span = v.span }), t else
  let res = let old = ctx.decl in if t = TUnknown then ctx.decl <- Some id; fun () -> ctx.decl <- old in
  let v = typecheck_expr v ctx in res(); if is_err v then err_expr else
  if v.typ = Prim.void_t then push_err_ret (Msg ("Void in assignment")) v.span ctx else
  if v.typ = Prim.void_t || var_info.typ = Prim.void_t then push_err_ret (Msg "Variable cannot be void") span ctx else
  if t = TUnknown then (var_info.typ <- v.typ; TEDeclID (id, v.typ, v), v.typ) else
  match conv_type t v.typ v.span ctx with
  | Error msg -> push_err_raw msg ctx; err_expr
  | Ok    c   -> TEDeclID (id, t, to_conv v c t), t

and typecheck_getter span info t v ctx =
  if v.expr <> EEmpty then push_err_ret (Msg "Getters cannot be defined") v.span ctx else
  let func_info = get_vinfo_id info.attrs.getter ctx in
  match func_info.typ with
  | TFunc (a, r) ->
    if a <> TUnit then push_err_ret (Msg ("Getter '" ^ func_info.name ^ "' must have no parameters")) span ctx else
    let v = { texpr = TEEmpty; typ = t; span = v.span } in
    if t = TUnknown then (info.typ <- r; TEDeclID (info.id, r, v), r) else
    if r <> t then push_err_ret (Should_be (string_of_t r ctx, string_of_t t ctx)) span ctx else
    TEDeclID (info.id, r, v), r
  | _ -> push_err_ret (Msg ("Getter '" ^ func_info.name ^ "' must be a function")) span ctx

and typecheck_lambda p t b ctx =
  let r = match t with TFunc (_, r) -> r | _ -> assert false in
  let old = ctx.ret in
  let p = map typecheck_param p ctx in
  ctx.ret <- Some r;
  let has_return = check_return b in
  let body = typecheck_expr b ctx in
  ctx.ret <- old;
  if r <> Prim.void_t && not has_return then push_err_ret (Msg ("Missing " ^ string_of_t r ctx ^ " return")) (get_last_span b) ctx else
  TELambda (p, t, body), t

and typecheck_param p ctx =
  match p.param with
  | PID (id, typ) -> { id; typ; span = p.span }
  | _             -> assert false

and check_return b =
  match b.expr with
  | EReturn _     -> true
  | EIf (_, t, e) -> check_return t && check_return e
  | EBlock stmts  -> List.exists (function {stmt = SExpr e} -> check_return e) stmts
  | _             -> false

and get_last_span b =
  match b.expr with
  | EBlock []     -> b.span
  | EBlock stmts  -> get_last_span (match (stmts |> List.rev |> List.hd).stmt with SExpr e -> e)
  | EIf (_, t, e) -> if e.expr = EEmpty then b.span else if check_return t then get_last_span e else get_last_span t
  | _              -> b.span

and typecheck_block stmts ctx =
  let stmts = map typecheck_stmt stmts ctx in
  match stmts with
  | [] -> TEBlock [],    TUnit
  | _  -> TEBlock stmts, (stmts |> List.rev |> List.hd).typ

and typecheck_ret e s ctx =
  let e = typecheck_expr e ctx in
  if is_err e then err_expr else
  match ctx.ret with
  | None                        -> push_err_ret (Msg "Return outside of function") s ctx
  | Some t when t = Prim.void_t -> if e.texpr <> TEEmpty then push_err_ret (Msg "Cannot return a value from a void function") e.span ctx else TEReturn e, e.typ
  | Some t when e.typ = TUnit   -> push_err_ret (Msg ("Empty return in " ^ string_of_t t ctx ^ " function")) (Span.stop s) ctx
  | Some t                      ->
    match conv_type t e.typ e.span ctx with
    | Error msg -> push_err_raw msg ctx; err_expr
    | Ok    c   -> TEReturn (to_conv e c t), t

and typecheck_stmt stmt ctx =
  match stmt.stmt with
  | SExpr e -> let e = typecheck_expr e ctx in { tstmt = TSExpr e; typ = e.typ; span = stmt.span }


let typecheck_item item ctx =
  let titem =
    match item.item with
    | IFunc (_, p, t, b) ->
      let r = match t with TFunc (_, r) -> r | _ -> assert false in
      let p = map typecheck_param p ctx in
      ctx.ret <- Some r;
      let var_info = get_vinfo_id item.id ctx in
      if var_info.attrs.extern then TIFunc (item.id, p, t, { texpr = TEEmpty; typ = TUnit; span = b.span }) else
      let has_return = check_return b in
      let body = typecheck_expr b ctx in
      ctx.ret <- None;
      if r <> Prim.void_t && not has_return then (push_err (Msg ("Missing " ^ string_of_t r ctx ^ " return")) (get_last_span b) ctx; TIFunc (item.id, p, t, { body with texpr = TEEmpty; typ = TUnknown })) else
      TIFunc (item.id, p, t, body)
    | IVar (_, t, v) ->
      let decl, t = typecheck_decl item.span item.id t v ctx in
      if (decl, t) = err_expr then TIVar (item.id, t, { texpr = TEEmpty; typ = TUnknown; span = v.span }) else
      let t, v = match decl with TEDeclID (_, t, v) -> t, v | _ -> assert false in
      TIVar (item.id, t, v)
  in { titem; span = item.span }

let typecheck_main id ctx =
  let info = get_vinfo_id id ctx in
  let p, r = match info.typ with TFunc (p, r) -> p, r | _ -> assert false in
  match p, r with
  | TUnit, r when r = Prim.int_t || r = Prim.void_t -> id
  | TTuple _, _                                     -> push_err (Msg "Main function must have no parameters") info.loc.span ctx; Id.none
  | _                                               -> push_err (Msg ("Main function must return either " ^ Prim.void_name ^ " or " ^ Prim.int_name)) info.loc.span ctx; Id.none
  

let typecheck_module (m:modul) ctx:tmodule =
  let items = map typecheck_item m.items ctx in
  let main = if m.main <> Id.none then typecheck_main m.main ctx else Id.none in
  { file = m.file; name = m.name; items; entry = m.entry; main }


let typecheck (m:modul) symbols =
  let ctx = { symbols; file = m.file; ret = None; decl = None; errors = [] } in
  let m = typecheck_module m ctx in
  m, ctx