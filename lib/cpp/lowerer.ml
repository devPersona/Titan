open Ast
open CppAst

let cpp_keywords = [
  (* TYPES       *) "auto"; "decltype"; "signed"; "unsigned"; "void"; "char"; "bool"; "short"; "int"; "float"; "long"; "double"; "char8_t"; "char16_t"; "char32_t"; "wchar_t";
  (* STATEMENTS  *) "if"; "else"; "while"; "for"; "break"; "continue"; "do"; "return"; "switch"; "case"; "default"; "throw"; "try"; "catch"; "static_assert"; "goto"; "co_await"; "co_return"; "co_yield";
  (* EXPRESSIONS *) "true"; "false"; "this"; "nullptr"; "sizeof"; "alignof"; "static_cast"; "reinterpret_cast"; "const_cast"; "dynamic_cast"; "typeid"; "asm";
  (* OPERATORS   *) "not"; "not_eq"; "and"; "or"; "xor"; "bitor"; "bitand"; "and_eq"; "or_eq"; "xor_eq"; "compl"; "new"; "delete";
  (* DECL        *) "struct"; "class"; "union"; "enum"; "using"; "typedef"; "namespace"; "alignas";
  (* TEMPLATE    *) "template"; "typename"; "concept"; "requires";
  (* ATTRIB      *) "consteval"; "constexpr"; "const"; "public"; "private"; "protected"; "static"; "inline"; "extern"; "friend"; "operator"; "volatile"; "virtual"; "explicit"; "noexcept"; "mutable"; "thread_local";  "register";  "export";
  (* MACROS      *) "NULL"; 
]

type space =
| ExprSpace
| StmtSpace
type ctx = {
  symbols:           Symbols.t;
  mutable space:         space;
  mutable headers: header list;
  mutable m:              Id.t;
}
type lower_results =
| LowerExpr of expr
| LowerStmt of stmt

let push_header header ctx =
  if not (List.mem header ctx.headers) then ctx.headers <- header :: ctx.headers

let ss_space space ctx =
  let old = ctx.space in
  ctx.space <- space;
  fun () -> ctx.space <- old

let map func list ctx = List.map (fun i -> func i ctx) list


let mangle (attrs:Symbols.symbol_attrs) output =
  if attrs.native <> "" then attrs.native else
  let bare = let rec loop len n = if n = "" then output else if n.[len - 1] = '_' then loop (len - 1) (String.sub n 0 (len - 1)) else n in loop (String.length output) output in
  if List.mem bare cpp_keywords then output ^ "_" else output

let  name_of (info: Symbols. var_info) ctx =
  let name = mangle info.attrs info.output in
  let ns   = if info.loc = None then "" else if (Option.get info.loc).file.id <> ctx.m then Filename.chop_extension (Option.get info.loc).file.name ^ "::" else "" in
  ns ^ name
let tname_of (info: Symbols.type_info) ctx =
  mangle info.attrs info.output

let get_name  id ctx =  name_of (Hashtbl.find ctx.symbols.vars  id) ctx
let get_tname id ctx = tname_of (Hashtbl.find ctx.symbols.types id) ctx


let get_expr      = function LowerExpr e -> e | _ -> assert false
let get_stmt      = function LowerStmt e -> e | _ -> assert false
let get_expr_stmt = function LowerStmt s -> s | LowerExpr e -> CppSExpr e
let get_stmt_expr = function LowerExpr e -> e | LowerStmt (CppSExpr e) -> e | _ -> assert false
let wrap_expr e ctx =
  match ctx.space with
  | ExprSpace -> LowerExpr e
  | StmtSpace -> LowerStmt (CppSExpr e)


let rec safe_to_dupe e =
  match e.texpr with
  | TELit    _          -> true
  | TEID     _          -> true
  | TELambda _          -> true
  | TEDeclID _          -> false (* breaks shit *)
  | TEBinOp (e1, _, e2) -> safe_to_dupe e1 && safe_to_dupe e2
  | TELUnOp (_, e)      -> safe_to_dupe e
  | TERUnOp (e, _)      -> safe_to_dupe e
  | TEBlock stmts       -> List.for_all (fun s -> match s.tstmt with TSExpr e -> safe_to_dupe e) stmts
  | TEReturn e          -> safe_to_dupe e
  | _                   -> false


let tmp_id() = Id.counter()
let make_tmp e = 
  let name = "__ttn_tmp_" ^ string_of_int (tmp_id()) in
  CppSDecl { name; typ = CppTRef (CppTRef CppTAuto); value = e }, name
let wrapper_lambda arg ret name =
  CppECall (
    CppELambda {
      ret = CppTDeclTAuto;
      params = [{ name; typ = CppTRef (CppTRef CppTAuto) }];
      body = [CppSReturn ret];
    },
    [],
    [arg]
  )



let lower_many func list ctx =
  let res, top = List.fold_left (fun (eacc, tacc) e -> let e, top = func e ctx in (e :: eacc, tacc @ top)) ([], []) list in
  List.rev res, top



let rec lower_type t ctx =
  match t with
  | TID (id, []) -> CppTName (get_tname id ctx)
  | TID (id, [(_, a)]) when id = Prim.ptr_id -> CppTPtr (lower_type a ctx)
  | TID (id, a ) -> CppTGeneric (get_tname id ctx, map lower_type (List.map snd a) ctx)
  | TTuple types -> CppTTuple (map lower_type types ctx)
  | TFunc (a, r) ->
    let a =
      match a with
      | TTuple types -> map lower_type types ctx
      | _            -> [lower_type a ctx]
    in CppTFunc (a, lower_type r ctx)
  | TUnit -> CppTUnit
  | _     -> assert false

let rec lower_expr e ctx =
  match e.texpr with
  | TEEmpty                -> wrap_expr CppEEmpty     ctx, []
  | TELit               l  -> wrap_expr (CppELit l)   ctx, []
  | TEID               id  -> lower_var   id          ctx
  | TEBinOp   (e1, op, e2) -> lower_binop e1 op e2    ctx
  | TELUnOp   (    op,  e) -> lower_lunop    op e     ctx
  | TEIf      (c,   t,  e) -> lower_if    c  t  e     ctx
  | TEWhile   (c,       b) -> lower_while c  b        ctx
  | TETuple   es           -> lower_tuple es e.typ    ctx
  | TECall    (t,   a    ) -> lower_call     t  a     ctx
  | TEGeneric (t,   a    ) -> lower_generic  t  a     ctx
  | TEIndex   (t,   i    ) -> lower_index    t  i     ctx
  | TEDeclID  (id,  t,  v) -> lower_decl  id t  v     ctx
  | TELambda  (p,   t,  b) -> lower_lambda p t  b     ctx
  | TEBlock   stmts        -> lower_block    stmts    ctx
  | TEReturn  e            -> lower_return   e        ctx
  | TEConv    (expr, c)    -> lower_conv expr c e.typ ctx
  | TERUnOp _ | TEType _ -> assert false

and lower_var id ctx =
  let var_info = Hashtbl.find ctx.symbols.vars id in
  if var_info.attrs.getter <> Id.none then
    let call_info = Hashtbl.find ctx.symbols.vars var_info.attrs.getter in
    wrap_expr (CppECall (CppEVar (name_of call_info ctx), [], [])) ctx, []
  else
    wrap_expr (CppEVar (name_of var_info ctx)) ctx, []

and lower_binop e1 op e2 ctx =
  let res = ss_space ExprSpace ctx in
  let needs_cast = op = Div && e1.typ <> Prim.float_t && e2.typ <> Prim.float_t in
  let e1, top1 = lower_expr e1 ctx in
  let e2, top2 = lower_expr e2 ctx in
  let e1 = if needs_cast then CppESCast (lower_type Prim.float_t ctx, get_expr e1) else get_expr e1 in
  res();
  wrap_expr (CppEBinOp (e1, op, get_expr e2)) ctx, top1 @ top2

and lower_lunop op e ctx =
  let res = ss_space ExprSpace ctx in
  let e, top = lower_expr e ctx in
  res();
  wrap_expr (CppELUnOp (op, get_expr e)) ctx, top


and lower_if c t e ctx =
  let res = ss_space ExprSpace ctx in
  let c, ctop = lower_expr c ctx in
  res();
  let t, ttop = lower_expr t ctx in
  let e, etop = lower_expr e ctx in
  match ctx.space with
  | ExprSpace -> LowerExpr (CppETri (get_expr c, get_expr t, get_expr e)), ctop @ ttop @ etop
  | StmtSpace ->
    let t = if ttop = [] then get_stmt t else CppSBlock (ttop @ [(get_stmt t)]) in
    let e = if etop = [] then get_stmt e else CppSBlock (etop @ [(get_stmt e)]) in
    LowerStmt (CppSIf  (get_expr c, t, e)), ctop

and lower_while c b ctx =
  let res = ss_space ExprSpace ctx in
  let c, ctop = lower_expr c ctx in
  res();
  let b, btop = lower_expr b ctx in
  let b = if btop = [] then get_expr_stmt b else CppSBlock (btop @ [(get_expr_stmt b)]) in
  LowerStmt (CppSWhile (get_expr c, b)), ctop

and lower_tuple exprs t ctx =
  let res = ss_space ExprSpace ctx in
  let exprs, top = lower_many lower_expr exprs ctx in
  res(); wrap_expr (CppETuple (List.map get_expr exprs, lower_type t ctx)) ctx, top

and lower_call t a ctx =
  let res        = ss_space ExprSpace ctx in
  let args_t     = match t.typ with TFunc (a, _) -> (match a with TTuple types -> types | _ -> [a]) | _ -> assert false in
  let generics, (t, ttop) =
    match t.texpr with
    | TEGeneric (t, g) -> List.map (fun (_, a) -> lower_type a ctx) g, lower_expr t ctx
    | _                -> [], lower_expr t ctx
  in
  let args, atop = lower_expr a ctx in
  match get_expr args, args_t with
  | CppETuple ([e], _), [_] ->                (* single argument *)
    res(); wrap_expr (CppECall (get_stmt_expr t, generics, [e])) ctx, ttop @ atop
  | CppETuple ([_], _), _ ->                  (* single applied argument *)
    let name = "__t" in
    let gets = List.mapi (fun i _ -> CppETupleAcc (CppEVar name, i)) args_t in
    let lambda = wrapper_lambda (get_expr args) (CppECall (get_expr t, generics, gets)) name in
    res(); wrap_expr lambda ctx, ttop @ atop
  | CppETuple (exprs, _), [TTuple types] ->   (* multi arguments single tuple param *)
    res(); wrap_expr (CppECall (get_stmt_expr t, generics, [CppETuple (exprs, lower_type (TTuple types) ctx)])) ctx, ttop @ atop
  | CppETuple (exprs, _), _ ->                (* multi argument *)
    res(); wrap_expr (CppECall (get_stmt_expr t, generics, exprs)) ctx, ttop @ atop
  | a, _ ->
    res(); wrap_expr (CppECall (get_stmt_expr t, generics, [a])) ctx, ttop @ atop

and lower_generic_args a ctx = 
  List.map (fun (_, a) -> lower_type a ctx) a

and lower_generic t a ctx =
  match t.texpr with
  | TEID id when id = Prim.sizeof_id -> wrap_expr (CppESizeOf (lower_generic_args a ctx |> List.hd)) ctx, []
  | TEID id ->
    let var_info = Hashtbl.find ctx.symbols.vars id in
    let call_info = Hashtbl.find ctx.symbols.vars var_info.attrs.getter in
    wrap_expr (CppECall (CppEVar (name_of call_info ctx), lower_generic_args a ctx, [])) ctx, []
  | _       -> assert false

and lower_index t i ctx =
  let res = ss_space ExprSpace ctx in
  let t, ttop =            lower_expr t ctx in
  let i, itop = lower_many lower_expr i ctx in
  res(); wrap_expr (CppEIndex (get_expr t, List.map get_expr i)) ctx, ttop @ itop

and lower_decl id t v ctx =
  let info = Hashtbl.find ctx.symbols.vars id in
  if info.attrs.getter <> Id.none then wrap_expr (CppEEmpty) ctx, [] else
  let res = ss_space ExprSpace ctx in
  let v, top = lower_expr v ctx in
  res();
  let typ  = lower_type t ctx in
  let name = get_name  id ctx in
  match ctx.space with
  | StmtSpace -> LowerStmt (CppSDecl { name; typ; value = get_expr v }), top
  | ExprSpace -> LowerExpr (CppEBinOp (CppEVar name, Asg, get_expr v)), top @ [CppSDecl { name; typ; value = CppEEmpty }]

and lower_lambda p t b ctx =
  let p = map lower_param p ctx in
  let ret = match t with TFunc (_, r) -> lower_type r ctx | _ -> assert false in
  let res = ss_space StmtSpace ctx in
  let b, top = lower_expr b ctx in
  res();
  let b =
    match get_stmt b with
    | CppSBlock stmts -> top @ stmts
    | b               -> top @ [b]
  in
  wrap_expr (CppELambda { ret; params = p; body = b }) ctx, []

and lower_param p ctx =
  { name = get_name p.id ctx; typ = lower_type p.typ ctx }

and lower_block stmts ctx =
  let res = ss_space StmtSpace ctx in
  let rec loop s acc =
    match s with
    | []           -> acc
    | head :: tail ->
      match head.tstmt with
      | TSExpr e ->
        let expr, top = lower_expr e ctx in
        loop tail (acc @ top @ [get_stmt expr])
    in
  res();
  match ctx.space with
  | StmtSpace -> LowerStmt (CppSBlock (loop stmts [])), []
  | ExprSpace -> LowerExpr (CppEBlock (loop stmts [])), []

and lower_stmt s ctx =
  match s.tstmt with
  | TSExpr e -> lower_expr e ctx

and lower_return old ctx =
  let res = ss_space ExprSpace ctx in
  let e, top = lower_expr old ctx in
  let e = get_expr e in
  res();
  match ctx.space with
  | StmtSpace -> LowerStmt (CppSReturn e), top
  | ExprSpace -> LowerExpr (CppEReturn (e, lower_type old.typ ctx)), top

and lower_conv e c t ctx =
  match e.typ, c, t with
  | t1, ConvBuiltin, t2 when t1 = Prim.ptr_wrap Prim.void_t ->
    let res = ss_space ExprSpace ctx in
    let e, top = lower_expr e ctx in 
    res(); wrap_expr (CppERCast (lower_type t2 ctx, get_expr e)) ctx, top
  | _ ->
    match e.texpr, c with
    | _, ConvNone | _, ConvBuiltin   -> lower_expr e ctx
    | TETuple exprs, ConvTuple convs ->
      let res = ss_space ExprSpace ctx in
      let exprs, tops = List.map2 (fun e c -> let e, t = lower_conv e c e.typ ctx in get_expr e, t) exprs convs |> List.split in 
      res();
      wrap_expr (CppETuple (exprs, lower_type e.typ ctx)) ctx, List.flatten tops
    | _, ConvTuple convs -> lower_tuple_conv e convs t ctx
    | _                  -> assert false

and lower_tuple_conv e convs t ctx =
  let name = "__t" in
  let types = match t with TTuple ts -> ts | _ -> assert false in
  let rec loop c t i acc =
    match c, t with
    | [], []    -> List.rev acc
    | [],_|_,[] -> assert false (* impossible *)
    | chead :: ctail, thead :: ttail ->
      match chead with
      | ConvNone     -> loop ctail ttail (i + 1) (CppETupleAcc (CppEVar name, i) :: acc)
      | ConvBuiltin  -> loop ctail ttail (i + 1) (CppESCast (lower_type thead ctx, CppETupleAcc (CppEVar name, i)) :: acc)
	  | ConvTuple cs ->
		let ts = match thead with TTuple ts -> ts | _ -> assert false in
		let gets = loop cs ts 0 [] in
		let lambda = wrapper_lambda (CppETupleAcc (CppEVar name, i)) (CppETuple (gets, lower_type thead ctx)) name in
		loop ctail ttail (i + 1) (lambda :: acc)
      | _            -> assert false
  in  
  let res = ss_space ExprSpace ctx in
  let gets = loop convs types 0 [] in
  let e, top = lower_expr e ctx in
  res(); wrap_expr (wrapper_lambda (get_expr e) (CppETuple (gets, lower_type t ctx)) name) ctx, top


let lower_generic_param p ctx =
  match p with
  | GPTypename id -> CppGPTypename (get_tname id ctx)
  | GPName     _  -> assert false

let lower_item i ctx =
  match i.titem with
  | TIVar (id, t, v) ->
    ctx.space <- ExprSpace;
    let v, top = lower_expr v ctx in
    CppIVar { name = get_name id ctx; typ = lower_type t ctx; value = get_expr v; }
  | TIFunc (id, p, t, b) ->
    let generics, ret =
      match t with
      | TPoly (p, (TFunc (_, r))) -> map lower_generic_param p ctx, lower_type r ctx
      | TFunc (_, r)              -> [], lower_type r ctx
      | _ -> assert false
    in
    let p = map lower_param p ctx in
    ctx.space <- StmtSpace;
    let b, top = lower_expr b ctx in
    let b =
      match get_stmt b with
      | CppSBlock stmts -> top @ stmts
      | b               -> top @ [b]
    in CppIFunc { name = get_name id ctx; ret; generics; params = p; body = b }

let get_main id ctx =
  let main = { name = "main"; ret = CppTName "int"; generics = []; params = []; body = [CppSReturn (CppELit (LInt 0))] } in
  if id = Id.none then CppIFunc main else
  let info = Hashtbl.find ctx.symbols.vars id in
    match info.typ with
    | TFunc (_, r) -> 
      if r = Prim.int_t then CppIFunc { main with body = [CppSReturn (CppECall (CppEVar (name_of info ctx), [], []))] }
      else CppIFunc { main with body = [CppSExpr (CppECall (CppEVar (name_of info ctx), [], [])); CppSReturn (CppELit (LInt 0))] }
    | _ -> assert false
  

let lower_module (m:tmodule) ctx =
  let keep i =
    match i.titem with
    | TIVar (id, _, _) | TIFunc (id, _, _, _) -> 
      let info = Hashtbl.find ctx.symbols.vars id in
      not (info.attrs.extern || info.attrs.getter <> Id.none)
  in
  let items = m.items |> List.filter keep |>  List.map (fun i -> lower_item i ctx) in
  ctx.m <- Id.none;
  let main = if not m.entry then None else Some (get_main m.main ctx) in
  { name = m.file.name; items; headers = List.rev ctx.headers; main }

let lower (m:tmodule) symbols = 
  let ctx = { symbols; space = StmtSpace; headers = []; m = m.file.id } in
  lower_module m ctx