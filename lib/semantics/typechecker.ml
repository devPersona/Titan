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

let err_e    = TEEmpty
let err_t    = TUnknown
let err_expr = err_e, err_t
let err_expr_full e = { e with texpr = err_e; typ = err_t }

let is_err texpr =
  let e, t = err_expr in
  texpr.texpr = e && texpr.typ = t

let rec is_unknown = function
  | TPoly (_, TUnknown)
  | TUnknown -> true
  | _ -> false

let push_err_raw msg ctx = ctx.errors <- msg :: ctx.errors
let push_err msg span ctx = ctx.errors <- (Err.make_in msg (Loc.make ctx.file span) :: ctx.errors)
let push_err_ret msg span ctx = push_err msg span ctx; err_expr



let rec has_tid t =
  match t with
  | TID _        -> true
  | TPoly (_, t) -> has_tid t
  | _            -> false
let rec get_tid t =
  match t with
  | TID (id, _) -> id
  | TPoly (_, t) -> get_tid t
  | _           -> assert false
let rec get_t t =
  match t with
  | TTuple [x]   -> x
  | TTuple types -> TTuple (List.map get_t types)
  | TFunc (a, r) -> TFunc (get_t a, get_t r)
  | _            -> t
let rec get_poly_base t =
  match t with
  | TPoly (_, t) -> get_poly_base t
  | _            -> get_t t
let get_tinfo_id id ctx =
  Hashtbl.find ctx.symbols.types id
let get_tinfo t = 
  get_tinfo_id (get_tid t)
let get_vinfo_id id ctx =
  Hashtbl.find ctx.symbols.vars id 
let rec get_func_return t =
  match t with
  | TFunc (_, r) -> r
  | TPoly (_, t) -> get_func_return t
  | _            -> assert false
let rec infer_func_return t r =
  match t with
  | TFunc (p, TUnknown) -> TFunc (p, r)
  | TPoly (p, t)        -> TPoly (p, infer_func_return t r)
  | _                   -> t



let string_of_tparam p ctx = 
  match p with
  | GPTypename id -> (get_tinfo_id id ctx).name
  | _ -> assert false
let rec string_of_t t ctx = 
  match t with
  | TID   (id, []) -> (get_tinfo_id id ctx).name
  | TID   (id, a ) -> (get_tinfo_id id ctx).name ^ "<" ^ String.concat ", " (map string_of_t (List.map snd a) ctx) ^ ">"
  | TTuple ts      -> "(" ^ String.concat ", " (map string_of_t ts ctx) ^ ")"
  | TFunc (p, r)   -> string_of_t p ctx ^ "->" ^ string_of_t r ctx
  | TPoly (p, t)   -> "<" ^ (String.concat ", " (List.map (fun p -> string_of_tparam p ctx) p)) ^ "> " ^ string_of_t t ctx  
  | TUnit          -> "()"
  | TUnknown       -> "Unknown"
  | _              -> assert false



let rec catch_poly_t t s ctx =
  match t with
  | TPoly _                 -> push_err (Msg "Missing type arguments") s ctx; true
  | TFunc (a, TPoly (_, r))
  | TFunc (a,           r ) -> catch_poly_t a s ctx || catch_poly_t r s ctx
  | TTuple types            -> List.fold_left (fun acc a -> acc || catch_poly_t a s ctx) false types
  | _                       -> false
let rec catch_void_t t s ctx =
  match t with
  | TID (id, [(_, a)]) when id <> Prim.ptr_id || a <> Prim.void_t -> false
  | TID (id, args)         -> List.fold_left (fun acc (_, t) -> acc || catch_void_t t s ctx) false args
  | TFunc (a, r)           -> catch_void_t a s ctx || (r <> Prim.void_t && catch_void_t r s ctx)
  | TTuple types           -> List.fold_left (fun acc t -> acc || catch_void_t t s ctx) false types
  | t when t = Prim.void_t -> push_err (Msg "Expression of type 'Void' has no value") s ctx; true
  | _                      -> false
let catch_all_t t s ctx =
  let void = catch_void_t t s ctx in
  let poly = catch_poly_t t s ctx in
  void || poly

let catch_invalid_e e ?(func = catch_all_t) ?(check_err = true) ctx =
  (check_err && is_err e) || func e.typ e.span ctx

let catch_misused_param t =
  let rec loop ids t =
    match t with
    | TID    (id, _) -> List.mem id ids
    | TTuple (types) -> List.exists (fun t -> loop ids t) types
    | _              -> false
  in
  match t with
  | TPoly (p, t) -> loop (List.map (function GPTypename id -> id | _ -> assert false) p) t
  | _            -> false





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
    match best_match t1_info.from t2, best_match t2_info.to_ t1 with
    | Some [i], None       -> of_impl i true
    | None,   Some [i]     -> of_impl i false
    | Some [], _|_, Some []
    | None,   None         -> should_be()
    | Some _, _| _, Some _ -> err (Msg ("Ambiguous conversion from " ^ string_of_t t1 ctx ^ " to " ^ string_of_t t2 ctx))
  end
  | _, _ when has_tid t1 -> begin
    match best_match (get_tinfo t1 ctx).from t2 with
    | Some [i] -> of_impl i true
    | Some []
    | None     -> should_be()
    | Some _   -> err (Msg ("Ambiguous conversion from " ^ string_of_t t1 ctx ^ " to " ^ string_of_t t2 ctx))
  end
  | _, _ when has_tid t2 -> begin
    match best_match (get_tinfo t1 ctx).from t2 with
    | Some [i] -> of_impl i true
    | Some []
    | None     -> should_be()
    | Some _   -> err (Msg ("Ambiguous conversion from " ^ string_of_t t2 ctx ^ " to " ^ string_of_t t1 ctx))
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
    let t1_from = best_match t1_info.from t2 in       (* t2 -> t1 *)
    let t1_to   = best_match t1_info.to_  t2 in       (* t1 -> t2 *)
    let t2_from = best_match t2_info.from t1 in       (* t1 -> t2 *)
    let t2_to   = best_match t2_info.to_  t1 in begin (* t2 -> t1 *)
    match t1_from, t1_to, t2_from, t2_to with
    | None,     None,     None,     None     -> should_be()
    | Some [i], None,     None,     None     -> ok (of_impl i  true) ConvNone t1
    | None,     Some [i], None,     None     -> ok (of_impl i false) ConvNone t2
    | None,     None,     Some [i], None     -> ok ConvNone (of_impl i  true) t2
    | None,     None,     None,     Some [i] -> ok ConvNone (of_impl i false) t1
    | None,     Some _,   Some _,   None     -> err (Msg ("Ambiguous conversion from "    ^ string_of_t t1 ctx ^ " to "  ^ string_of_t t2 ctx))
    | Some _,   None,     None,     Some _   -> err (Msg ("Ambiguous conversion from "    ^ string_of_t t2 ctx ^ " to "  ^ string_of_t t1 ctx))
    | _                                      -> err (Msg ("Ambiguous conversion between " ^ string_of_t t1 ctx ^ " and " ^ string_of_t t2 ctx))
  end
  | _, _ when has_tid t1 ->
    let t1_info = get_tinfo t1 ctx in
    let t1_from = best_match t1_info.from t2 in       (* t2 -> t1 *)
    let t1_to   = best_match t1_info.to_  t2 in begin (* t1 -> t2 *)
    match t1_from, t1_to with
    | None,     None     -> should_be()
    | Some [i], None     -> ok (of_impl i  true) ConvNone t1
    | None,     Some [i] -> ok (of_impl i false) ConvNone t2
    | Some _,   _
    |_,         Some _   -> err (Msg ("Ambiguous conversion between " ^ string_of_t t1 ctx ^ " and " ^ string_of_t t2 ctx))
  end
  | _, _ when has_tid t2 ->
    let t2_info = get_tinfo t2 ctx in
    let t2_from = best_match t2_info.from t1 in       (* t2 -> t1 *)
    let t2_to   = best_match t2_info.to_  t1 in begin (* t1 -> t2 *)
    match t2_from, t2_to with
    | None,     None     -> should_be()
    | Some [i], None     -> ok (of_impl i  true) ConvNone t2
    | None,     Some [i] -> ok (of_impl i false) ConvNone t1
    | Some _,   _
    | _,        Some _   -> err (Msg ("Ambiguous conversion between " ^ string_of_t t1 ctx ^ " and " ^ string_of_t t2 ctx))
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


and bind_generics_t args_map t =
  let rec loop t =
    match t with
    | TID (id, _) when List.exists (fun (i, _) -> i = id) args_map -> List.assoc id args_map
    | TID (id, args) ->
      let bound = List.map (fun (id, t) -> (id, bind_generics_t args_map t)) args in
      TID (id, bound)
    | TTuple types -> TTuple (List.map loop types)
    | TFunc (p, r) -> TFunc (loop p, loop r)
    | TPoly (a, t) -> TPoly (a, loop t)
    | _ -> t
  in loop t

let bind_generics_from types t =
  let rec loop ts acc =
    match ts with
    | [] -> acc
    | head :: tail ->
      match head with
      | TID (id, args) -> acc @ args
      | TTuple types   -> loop types acc
      | TFunc (p, r)   -> loop [r] (loop [p] acc)
      | _              -> assert false
  in
  bind_generics_t (loop types []) t


let rec check_type t =
  match t with
  | TID   (id, _ ) when id = Prim.ptr_id -> t
  | _ when t = Prim.void_t -> err_t
  | _ when t = TUnit       -> err_t
  | TID (_, args)          -> let args = List.map (fun (_, t) -> check_type t) args in if List.mem err_t args then err_t else t
  | TTuple types -> let types = List.map check_type types in if List.mem err_t types then err_t else t
  | TFunc (p, r) -> begin
    let allowed t = t = Prim.void_t || t = TUnit in
    match p, r with
    | _, _ when allowed p && allowed r -> t
    | _, _ when allowed p -> let r = check_type r in if r = err_t then err_t else t
    | _, _ when allowed r -> let p = check_type p in if p = err_t then err_t else t
    | _                   -> let p, r = check_type p, check_type r in if p = err_t || r = err_t then err_t else t
  end
  | _ -> t


let rec typecheck_expr (e:expr) ctx =
  let s = e.span in
  let texpr, typ = 
    match e.expr with
    | EEmpty                -> TEEmpty, TUnit
    | ELit      l           -> TELit l, typeof_lit l
    | EID       id          -> typecheck_var   e id       ctx
    | EBinOp   (e1, op, e2) -> typecheck_binop e e1 op e2 ctx
    | ELUnOp   (    op, e ) -> typecheck_lunop      op e  ctx
    | ERUnOp   (e1, op    ) -> typecheck_runop   e  op    ctx
    | EIf      (c,  t,  e ) -> typecheck_if c t e         ctx
    | EWhile   (c,  b     ) -> typecheck_while c b        ctx
    | ETuple    exprs       -> typecheck_tuple exprs      ctx
    | ECall    (t, a)       -> typecheck_call    t a      ctx
    | EGeneric (t, a)       -> typecheck_generic t a      ctx
    | EIndex   (t, i)       -> typecheck_index   t i      ctx
    | EDeclID  (id, t, v)   -> typecheck_decl s id t v    ctx
    | ELambda  (p, t,  b)   -> typecheck_lambda p  t b    ctx
    | EBlock   stmts        -> typecheck_block  stmts     ctx
    | EReturn  r            -> typecheck_ret    r e.span  ctx
    | EType    t            -> TEType t, TUnit
    | EVar _ | EArray _ | EDecl _ -> assert false
  in { texpr; typ; span = s }

and typecheck_var e id ctx =
  match ctx.decl with
  | Some i when i = id -> push_err_ret (Msg "Variable used recursively without type hint") e.span ctx
  | _                  -> let t = (get_vinfo_id id ctx).typ in if t = err_t then err_expr else TEID id, t

and typecheck_binop e e1 op e2 ctx =
  let e1   = typecheck_expr  e1 ctx in
  let e2   = typecheck_expr  e2 ctx in
  let err1 = catch_invalid_e e1 ctx in
  let err2 = catch_invalid_e e2 ctx in
  if err1 || err2 then err_expr else
  if e1.typ = TUnknown then push_err_ret (Msg "Cannot infer type") e1.span ctx else
  if e2.typ = TUnknown then push_err_ret (Msg "Cannot infer type") e2.span ctx else
  let invalid() = push_err_ret (Msg ("Operator '" ^ Token.string_of_op op ^ "' does not apply to " ^ string_of_t e1.typ ctx ^ " and " ^ string_of_t e2.typ ctx)) e.span ctx in
  match op with
  | Asg -> typecheck_asg e1 op e2 ctx
  | _   ->
    if not (has_tid e1.typ) then invalid() else
    let t_info = get_tinfo e1.typ ctx in
    let fallback t = 
      match best_op_match t_info.ops op t with
      | None  
      | Some [] -> invalid()
      | Some (_ :: _ :: _) -> push_err_ret (Msg ("Ambiguous operation '" ^ Token.string_of_op op ^ "' between " ^ string_of_t e1.typ ctx ^ " and " ^ string_of_t e2.typ ctx)) e.span ctx
      | Some [o] ->
        match o.impl with
        | ImplBuiltin   -> TEBinOp (e1, op, e2), bind_generics_from [e1.typ; e2.typ] o.res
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
  let e = typecheck_expr e ctx in
  if catch_invalid_e e ctx then err_expr else
  match op with
  | BAnd -> typecheck_addr e ctx
  | _    ->
    let invalid() = push_err_ret (Msg ("Operator '" ^ Token.string_of_op op ^ "' does not apply to " ^ string_of_t e.typ ctx)) e.span ctx in
    if not (has_tid e.typ) then invalid() else
    let t_info = get_tinfo e.typ ctx in
    match best_op_match t_info.ops op TUnit with
    | None  
    | Some [] -> invalid()
    | Some (_ :: _ :: _) -> push_err_ret (Msg ("Ambiguous unary operation '" ^ Token.string_of_op op ^ "' for " ^ string_of_t e.typ ctx)) e.span ctx
    | Some [o] ->
      match o.impl with
      | ImplBuiltin   -> TELUnOp (op, e), bind_generics_from [e.typ] o.res
      | ImplMethod id -> assert false

and typecheck_addr e ctx =
  if not (is_lvalue e) then push_err_ret (Msg "Expression must be an lvalue") e.span ctx else
  let t =
    if not (has_tid e.typ) then Some (Prim.ptr_wrap e.typ) else
    match best_op_match (get_tinfo e.typ ctx).ops BAnd TUnit with
    | Some []
    | None   -> Some (Prim.ptr_wrap e.typ)
    | Some (_ :: _ :: _) ->
      push_err (Msg ("Ambiguous unary operation '" ^ Token.string_of_op BAnd ^ "' for " ^ string_of_t e.typ ctx)) e.span ctx; None
    | Some [e] ->
      match e.impl with
      | ImplMethod id -> assert false
      | ImplBuiltin   -> Some e.res
    in if t = None then err_expr else
      TELUnOp (BAnd, e), Option.get t
  

and typecheck_runop e op ctx =
  assert false


and typecheck_if c t e ctx =
  let con  = typecheck_expr  c   ctx in
  let tru  = typecheck_expr  t   ctx in
  let els  = typecheck_expr  e   ctx in
  let errc = catch_invalid_e con ctx in
  let errt = catch_invalid_e tru ~func:(catch_poly_t) ctx in
  let erre = catch_invalid_e els ~func:(catch_poly_t) ctx in
  if errc || errt || erre then err_expr else
  match conv_type Prim.bool_t con.typ c.span ctx with
  | Error msg -> push_err_raw msg ctx; err_expr
  | Ok    c   ->
    let con = to_conv con c Prim.bool_t in
    if els.texpr = TEEmpty then TEIf (con, tru, els), Prim.void_t else
    match join_type tru.typ els.typ e.span ctx with
    | Ok (c1, c2, t) -> TEIf (con, to_conv tru c1 t, to_conv els c2 t), t
    | Error msg      -> ctx.errors <- msg :: ctx.errors; err_expr

and typecheck_while c b ctx =
  let con  = typecheck_expr c ctx in
  let b    = typecheck_expr b ctx in
  if catch_invalid_e con ctx then err_expr else
    match conv_type Prim.bool_t con.typ c.span ctx with
    | Error msg -> push_err_raw msg ctx; err_expr
    | Ok    c   -> TEWhile (to_conv con c Prim.bool_t, b), Prim.void_t


and typecheck_tuple exprs ctx =
  match exprs with
  | [x] -> let e = typecheck_expr x ctx in if catch_invalid_e e ctx then err_expr else TETuple [e], e.typ
  | _   ->
    let rec check_all exprs err acc_e acc_t = 
      match exprs with
      | []           -> if err then err_expr else TETuple (List.rev acc_e), TTuple (List.rev acc_t)
      | head :: tail -> let e = typecheck_expr head ctx in check_all tail (catch_invalid_e e ctx || err) (e :: acc_e) (e.typ :: acc_t)
    in check_all exprs false [] []



and typecheck_call target a ctx = (* REWRITE LATER *)
  let target = typecheck_expr target ctx in
  if catch_invalid_e target ctx then err_expr else
  match target.typ with
  | TFunc (p, r) ->
    let a = typecheck_expr a ctx in
    if catch_invalid_e a ctx then err_expr else begin
    match conv_type p a.typ a.span ctx with (* TODO: unpack tuples for better error span *)
    | Error msg -> push_err_raw msg ctx; err_expr
    | Ok    c   -> TECall (target, to_conv a c p), r
  end
  | TPoly (g, TFunc (p, r)) ->
    let ids = List.map (function GPTypename id -> id | _ -> assert false) g in
    let get_generic_map p t =
      let rec loop p a (acc: (Id.t * Ast.t) list) =
        match p, t with
        | [], [] -> List.rev acc
        | [], _  -> assert false
        | _, []  -> assert false
        | p :: pr, t :: tr ->
          match p, t with
          | TID (id, _), _ when List.mem id ids && not (List.mem id (List.map fst acc)) -> loop pr tr ((id, t) :: acc)
          | TID (id1, as1), TID (id2, as2) -> assert false
          | _ -> assert false
      in loop p t []
    in
    let a = typecheck_expr a ctx in
    assert false
  | _ -> push_err_ret (Msg (string_of_t target.typ ctx ^ " cannot be called")) target.span ctx

and typecheck_generic target args ctx = (* REWRITE LATER *)
  let target = typecheck_expr target ctx in
  if catch_invalid_e ~func:(catch_void_t) target ctx then err_expr else
  match target.typ with
  | TPoly (p, t) ->
    let rec bind p a acc = 
      match p, a with
      | [], [] -> Some (List.rev acc)
      | [], _  -> push_err (Msg ("Too many type arguments for " ^ string_of_t target.typ ctx)) target.span ctx; None
      | _,  [] -> push_err (Msg ("Too few type arguments for " ^ string_of_t target.typ ctx)) target.span ctx; None
      | ph :: pr, (_, t) :: ar ->
        match ph, t with
        | GPTypename id, t -> bind pr ar ((id, t) :: acc)
        | _                -> assert false
    in
    let args = bind p args [] in if args = None then err_expr else
    let args = Option.get args in
    let typ  = bind_generics_t args t in
    TEGeneric (target, args), typ
  | _ -> push_err_ret (Msg ("Cannot apply type arguments to " ^ string_of_t target.typ ctx)) target.span ctx

and typecheck_index t i ctx = (* REDESIGN LATER *)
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
    | ImplBuiltin   -> TEIndex (t, i), bind_generics_from [t.typ] e.res



and typecheck_decl span id t v ctx =
  let var_info = get_vinfo_id id ctx in
  if var_info.attrs.getter <> Id.none then typecheck_getter span var_info t v ctx else
  if v.expr = EEmpty && is_unknown t  then push_err_ret (Msg ("Missing type hint for variable '" ^ var_info.name ^ "'")) span ctx else
  if v.expr = EEmpty then if catch_misused_param t then push_err_ret (Msg "") span ctx else if catch_void_t t v.span ctx then err_expr else TEDeclID (id, t, { texpr = TEEmpty; typ = t; span = v.span }), t else
  let res = let old = ctx.decl in if is_unknown t then ctx.decl <- Some id; fun () -> ctx.decl <- old in
  let v = typecheck_expr v ctx in res(); if catch_invalid_e ~func:(catch_void_t) v ctx then err_expr else
  let declared = t in
  let t =
    match t with
    | TPoly (p, TUnknown) -> var_info.typ <- TPoly (p, v.typ); TPoly (p, v.typ)
    | TUnknown            -> var_info.typ <- v.typ; v.typ
    | _                   -> t
  in
  if catch_misused_param t then push_err_ret (Msg "") span ctx else
  let expected = 
    match declared with
    | TPoly _ -> get_poly_base t 
    | _       -> t
  in
  match conv_type expected v.typ v.span ctx with
  | Error msg -> push_err_raw msg ctx; err_expr
  | Ok    c   -> TEDeclID (id, t, to_conv v c t), t

and typecheck_getter span info t v ctx = (* REWRITE LATER *)
  if v.expr <> EEmpty then push_err_ret (Msg "Getters cannot be defined") v.span ctx else
  let func_info = get_vinfo_id info.attrs.getter ctx in
  match func_info.typ with
  | TPoly (_, TFunc (a, r))
  | TFunc (a, r) ->
    let p = match func_info.typ with TPoly (p, _) -> TPoly (p, r) | _ -> r in
    if a <> TUnit then push_err_ret (Msg ("Getter '" ^ func_info.name ^ "' must have no parameters")) span ctx else
    let v = { texpr = TEEmpty; typ = t; span = v.span } in
    let t = if is_unknown t then (info.typ <- p; p) else t in
    if r <> (get_poly_base t) then push_err_ret (Should_be (string_of_t r ctx, string_of_t t ctx)) span ctx else
    TEDeclID (info.id, r, v), r
  | _ -> push_err_ret (Msg ("Getter '" ^ func_info.name ^ "' must be a function")) span ctx

and typecheck_lambda p t b ctx =
  let r = get_func_return t in
  let old = ctx.ret in
  let p = map typecheck_param p ctx in
  ctx.ret <- Some r;
  let has_return = check_return b in
  let body = typecheck_expr b ctx in
  let r = if Option.get ctx.ret = TUnknown then Prim.void_t else Option.get ctx.ret in
  ctx.ret <- old;
  let t = infer_func_return t r in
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
  | [] -> TEBlock [], Prim.void_t
  | _  -> let e = match (stmts |> List.rev |> List.hd).tstmt with TSExpr e -> e in if is_err e then err_expr else TEBlock stmts, e.typ

and typecheck_ret e s ctx =
  let e = typecheck_expr e ctx in
  if is_err e then err_expr else
  match ctx.ret with
  | None                        -> push_err_ret (Msg "Return outside of function") s ctx
  | Some TUnknown               -> if e.typ = TUnit then (ctx.ret <- Some Prim.void_t; TEReturn e, e.typ) else (ctx.ret <- Some e.typ; TEReturn e, e.typ)
  | Some t when t = Prim.void_t -> if e.texpr <> TEEmpty then push_err_ret (Msg "Cannot return a value from a void function") e.span ctx else TEReturn e, Prim.void_t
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
      let r = get_func_return t in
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
  match info.typ with
  | TPoly _      -> push_err (Msg "Main function must have no type parameters") ((Option.get info.loc).span) ctx; Id.none
  | TFunc (p, r) -> begin
    match p, r with
    | TUnit, r when r = Prim.int_t || r = Prim.void_t -> id
    | TTuple _, _                                     -> push_err (Msg "Main function must have no parameters") (Option.get info.loc).span ctx; Id.none
    | _                                               -> push_err (Msg ("Main function must return either " ^ Prim.void_name ^ " or " ^ Prim.int_name)) (Option.get info.loc).span ctx; Id.none
  end
  | _ -> assert false


let typecheck_module (m:modul) ctx:tmodule =
  let items = map typecheck_item m.items ctx in
  let main = if m.main <> Id.none then typecheck_main m.main ctx else Id.none in
  { file = m.file; name = m.name; items; entry = m.entry; main }


let typecheck (m:modul) symbols =
  let ctx = { symbols; file = m.file; ret = None; decl = None; errors = [] } in
  let m = typecheck_module m ctx in
  m, ctx