open Ast
open Prim
open Symbols

type env = {
  mutable parent:         env option;
  mutable curr: (string * Id.t) list;
}
type ctx = {
  symbols:                  Symbols.t;
  mutable local: (string * Id.t) list;
  mutable env:                    env;
  mutable file:                File.t;
  mutable errors:          Err.t list;
}

let map func list ctx = List.map (fun i -> func i ctx) list


let push_var (info:var_info) ctx =
  Hashtbl.add ctx.symbols.vars info.id info;
  ctx.env.curr <- (info.name, info.id) :: ctx.env.curr
let push_type (info:type_info) ctx =
  Hashtbl.add ctx.symbols.types info.id info
let push_local info ctx =
  ctx.local <- (info.name, info.id) :: ctx.local
let push_env ctx =
  ctx.env <- { parent = Some ctx.env; curr = [] }
let push_err kind span ctx =
  ctx.errors <- (Err.make_in kind (Loc.make ctx.file span)) :: ctx.errors

let ss_env ctx = 
  let env = ctx.env in
  push_env ctx;
  fun () -> ctx.env <- env

let ss_local ctx =
  let local = ctx.local in
  fun () -> ctx.local <- local

let get_var_opt name ctx =
  let rec check env =
    match List.assoc_opt name env.curr with
    | Some id -> Some id
    | None    ->
      match env.parent with
      | Some p -> check p
      | None   -> None
  in check ctx.env

let type_exists name ctx =
  List.exists (fun (n, _) -> n = name) ctx.local

let get_type name ctx = 
  List.assoc name ctx.local 

let check_attr_dupes a ctx =
  let rec filter a acc =
    match a with
    | []           -> List.rev acc
    | head :: tail ->
      if Attr.allowed_dupe head then filter tail (head :: acc) else
      if List.exists (Attr.is_same head) acc then (push_err (Msg ("Duplicated '" ^ Attr.name head ^ "' attribute")) head.span ctx; filter tail acc) else
      filter tail (head :: acc)
  in filter a []

let check_expr_attrs e attrs ctx =
  let rec check a acc =
    match a with
    | []           -> List.rev acc
    | head :: tail -> 
      if not (Attr.allowed_in_expr head e) then (push_err (Msg ("Attribute '" ^ Attr.name head ^ "' cannot apply to expression")) head.span ctx; check tail acc) else
      check tail (head :: acc)
  in check (check_attr_dupes attrs ctx) []

let check_item_attrs i ctx =  
  let rec check a acc =
    match a with
    | []           -> List.rev acc
    | head :: tail -> 
      if not (Attr.allowed_in_item head i.item) then (push_err (Msg ("Attribute '" ^ Attr.name head ^ "' cannot apply to item")) head.span ctx; check tail acc) else
      check tail (head :: acc)
  in check (check_attr_dupes i.attrs ctx) []

let rec resolve_type t ctx =
  match t with
  | TName  n        -> resolve_type_name n ctx
  | TGeneric (n, a) -> resolve_generic_type n a ctx
  | TPoly (p, t)    -> resolve_poly p t ctx
  | TTuple ts       -> TTuple (List.map (fun t -> resolve_type t ctx) ts)
  | TFunc (p, r)    -> TFunc  (resolve_type p ctx, resolve_type r ctx)
  | _               -> t

and resolve_type_name n ctx =
  match List.assoc_opt n.name ctx.local with
  | None    -> push_err (Undefined_t n.name) n.span ctx; TUnknown
  | Some id -> 
    let info = Hashtbl.find ctx.symbols.types id in
    match info.params with
    | [] -> TID (id, [])
    | _  -> push_err (Msg ("Too many few arguments for type '" ^ n.name ^ "'")) n.span ctx; TUnknown

and resolve_generic_type n a ctx =
  let id = 
    match List.assoc_opt n.name ctx.local with
    | Some id -> id
    | None    -> push_err (Undefined_t n.name) n.span ctx; Id.none
  in
  if id = Id.none then TUnknown else
  let info = Hashtbl.find ctx.symbols.types id in
  let rec bind (p:generic_param list) a acc =
    match p, a with
    | [], []             -> List.rev acc
    | [], _              -> push_err (Msg ("Too many few arguments for type '"  ^ n.name ^ "'")) n.span ctx; []
    | _, []              -> push_err (Msg ("Too many many arguments for type '" ^ n.name ^ "'")) n.span ctx; []
    | ph :: pr, ah :: ar -> 
      match ph, ah with
      | GPName      _, _ -> assert false
      | GPTypename id, t -> bind pr ar ((id, resolve_type t ctx) :: acc)
  in
  let args = bind info.params a [] in
  if args = [] then TUnknown else
  TID (id, args)

and resolve_poly params typ ctx =
  let rec loop p acc =
    match p with
    | []                  -> List.rev acc
    | GPName name :: rest ->
      let info = Symbols.make_param name.name in
      push_type info ctx;
      push_local info ctx;
      loop rest (GPTypename info.id :: acc)
    | head :: tail -> loop tail (head :: acc)
  in
  let params = loop params [] in
  TPoly (params, resolve_type typ ctx)


and resolve_expr (e:expr) ctx =
  let a = check_expr_attrs e.expr (resolve_attrs e.attrs ctx) ctx in
  let expr    = 
    match e.expr with
    | EVar     n            -> resolve_var n e.span ctx
    | EBinOp   (e1, op, e2) -> let e1 = resolve_expr e1 ctx in EBinOp (e1, op, resolve_expr e2 ctx)
    | ELUnOp   (    op, e ) -> let e  = resolve_expr e  ctx in ELUnOp (op, e)
    | ERUnOp   (e,  op    ) -> let e  = resolve_expr e  ctx in ERUnOp (e, op)
    | ETuple   exprs        -> ETuple (map resolve_expr exprs ctx)
    | EArray   exprs        -> EArray (map resolve_expr exprs ctx)
    | ECall    (t, a)       -> resolve_call    t a ctx
    | EGeneric (t, a)       -> resolve_generic t a ctx
    | EIndex   (t, i)       -> let t = resolve_expr t ctx in EIndex   (t, map resolve_expr i ctx) 
    | EIf      (c, t, e)    -> resolve_if     c t e ctx
    | EWhile   (c, b)       -> resolve_while  c b   ctx
    | EDecl    (n, t, v)    -> resolve_decl a n t v ctx
    | ELambda  (p, t, b)    -> resolve_lambda p t b ctx
    | EBlock   stmts        -> resolve_block  stmts ctx
    | EReturn  e            -> EReturn (resolve_expr e ctx)
    | EType    t            -> EType   (resolve_type t ctx)
    | EEmpty | ELit _ | EID _ | EDeclID _ -> e.expr
  in { e with expr; attrs = a }

and resolve_var n span ctx =
  match get_var_opt n ctx with
  | Some id -> EID id
  | None    ->
    match type_exists n ctx with
    | true  -> EType (TID (get_type n ctx, []))
    | false -> push_err (Undefined n) span ctx; EEmpty

and resolve_generic_args args ctx =
  List.map (fun (id, a) -> (id, resolve_type a ctx)) args

and resolve_call target args ctx =
  let target = 
    match target.expr with
    | EGeneric (t, a) -> { target with expr = EGeneric (resolve_expr t ctx, resolve_generic_args a ctx) }
    | _               -> resolve_expr target ctx
  in
  ECall (target, resolve_expr args ctx)

and resolve_generic target args ctx =
  let target = resolve_expr target ctx in EGeneric (target, resolve_generic_args args ctx)
  (* match target.expr with
  | EID id when (Hashtbl.find ctx.symbols.vars id).attrs.getter <> Id.none -> EGeneric (target, resolve_generic_args args ctx)
  | EID id -> push_err (Msg ("Variable " ^ (Hashtbl.find ctx.symbols.vars id).name ^ " must be a getter")) target.span ctx; EEmpty
  | _      -> push_err (Msg "Cannot apply type parameters to expression") target.span ctx; EEmpty *)


and resolve_if c t e ctx =
  let cres = ss_env ctx in
  let c = resolve_expr c ctx in
  let tres = ss_env ctx in
  let t = resolve_expr t ctx in
  tres();
  let e = resolve_expr e ctx in
  cres();
  EIf (c, t, e)

and resolve_while c b ctx =
  let res = ss_env ctx in
  let c = resolve_expr c ctx in
  let b = resolve_expr b ctx in
  res();
  EWhile (c, b)

and declare ?(kind = VKVar) (n:name) ?(resolve_t = true) ?(attrs = Symbols.attrs_default()) t ctx =
  let t = if resolve_t then resolve_type t ctx else t in
  let id = Id.var() in
  push_var (Symbols.make_var id n.name n.name (Some (Loc.make ctx.file n.span)) kind t attrs) ctx;
  id, t

and resolve_decl attrs n t v ctx =
  let attrs = build_attrs attrs ctx in
  let res = match t with TPoly _ -> ss_local ctx | _ -> fun()->() in
  let (id, t), v =
    if attrs.rec_ then
      let decl = declare n t ctx in
      let v = resolve_expr v ctx in
      decl, v
    else
      let t = resolve_type t ctx in
      let v = resolve_expr v ctx in
      let decl = declare ~resolve_t:(false) n t ctx in
      decl, v
  in
  res();
  Hashtbl.replace ctx.symbols.vars id { (Hashtbl.find ctx.symbols.vars id) with attrs };
  EDeclID (id, t, v)

and resolve_lambda p t b ctx =
  let res = ss_env ctx in
  let p = map resolve_param p ctx in
  let t = resolve_type t ctx in
  let b =
    match b.expr with
    | EBlock stmts -> { b with expr = EBlock (map resolve_stmt stmts ctx) }
    | _            -> resolve_expr b ctx
  in
  res();
  ELambda (p, t, b)

and resolve_param p ctx =
  match p.param with
  | PID _        -> assert false
  | PName (n, t) ->
    let id, t = declare ~kind:(VKParam) n t ctx in
    { p with param = PID (id, t) }


and resolve_block stmts ctx =
  let res = ss_env ctx in
  let stmts = map resolve_stmt stmts ctx in
  res();
  EBlock stmts

and resolve_stmt s ctx =
  let stmt = 
    match s.stmt with
    | SExpr e -> SExpr (resolve_expr e ctx)
  in { s with stmt }


and resolve_meta (n:name) args ctx =
  let err msg = push_err msg n.span ctx; None in
  if not (Attr.is_valid n.name) then err (Invalid ("attribute: '" ^ n.name ^ "'")) else
  match List.length args - Attr.arg_count n.name with
  | 0 -> 
    let func = 
      match n.name with
      | "rec"    -> resolve_rec
      | "native" -> resolve_native
      | "get"    -> resolve_get
      | _        -> assert false
    in
    func args ctx
  | i -> err (Msg ("Too " ^ (if i > 0 then "many" else "few") ^ " arguments for attribute '" ^ n.name ^ "'"))

and resolve_rec args ctx =
  Some (Attr.make AttrRec (Span.make 0 0))

and resolve_native args ctx =
  let a = List.hd args in
  match a.arg with
  | MAExpr e -> 
    let name =
      match e.expr with
      | ELit (LString s) -> Some s
      | _ -> push_err (Expected "string") a.span ctx; None
    in if name = None then None else
    Some (Attr.make (AttrNative (Option.get name)) (Span.make 0 0))

and resolve_get args ctx =
  let a = List.hd args in
  match a.arg with
  | MAExpr e ->
    let id =
      match (resolve_expr e ctx).expr with
      | EEmpty -> None
      | EID id -> Some id
      | _      -> push_err (Expected "identifier") e.span ctx; None
    in if id = None then None else
    Some (Attr.make (AttrGet (Option.get id)) (Span.make 0 0))

and resolve_attrs attrs ctx:attr list =
  let rec fold acc a =
    match a.attr with
    | AttrMeta (n, args) -> let res = resolve_meta n args ctx in if res = None then acc else { (Option.get res) with span = a.span } :: acc
    | _                  -> a :: acc
  in attrs |> List.fold_left fold [] |> List.rev

and build_attrs attrs ?(default = Symbols.attrs_default()) ctx:symbol_attrs =
  let rec loop a info =
    match a with
    | []           -> info
    | head :: tail ->
      match head.attr with
      | AttrExtern   -> loop tail { info with extern = true }
      | AttrRec      -> loop tail { info with rec_   = true }
      | AttrNative n -> loop tail { info with native = n    }
      | AttrGet   id -> loop tail { info with getter = id   }
      | AttrMeta   _ -> assert false
  in loop (resolve_attrs attrs ctx) default


let resolve_item i ctx =
  let item, id =
    match i.item with
    | IVar  (n, t, v) ->
	    let attrs = build_attrs i.attrs ctx in
      let id, t = declare ~kind:VKGlobalVar ~attrs:attrs n t ctx in
      if attrs.extern && v.expr != EEmpty then push_err (Msg ("Definition of extern variable '" ^ n.name ^ "'")) v.span ctx;
      let v = resolve_expr v ctx in
      IVar (n, t, v), id
    | IFunc (n, p, t, b) ->
	    let attrs = build_attrs i.attrs ctx in
      let res_local = ss_local ctx in
      let id, t = declare ~kind:(VKGlobalFunc) ~attrs:attrs n t ctx in
      let res = ss_env ctx in
      let p = map resolve_param p ctx in
      if attrs.extern && b.expr != EEmpty then push_err (Msg ("Definition of extern function '" ^ n.name ^ "'")) b.span ctx;
      let b =
        match b.expr with
        | EBlock stmts -> { b with expr = EBlock (map resolve_stmt stmts ctx) }
        | _            -> resolve_expr b ctx
      in
      res();
      res_local();
      IFunc (n, p, t, b), id
  in { i with item; id }

let resolve_module (m:modul) ctx =
  ctx.file <- m.file;
  let items = map resolve_item m.items ctx in
  let main = if not m.entry then Id.none else
    match List.find_opt (fun i -> match i.item with IFunc (name, _, _, _) -> name.name = "main" | _ -> false) items with
    | Some i -> i.id
    | None   -> Id.none
  in
  { m with items; main }

let resolve (m:modul) =
  let get_tids  = List.map (fun (t:type_info) -> t.id) in
  let get_vids  = List.map (fun (t:var_info)  -> t.id) in
  let combine f l = List.combine (f l) l in
  let std_tnames = Prim.std_types |> List.map (fun (t:type_info) -> t.name) in
  let std_vnames = Prim.std_vars |> List.map (fun (t:var_info) -> t.name) in
  let types     = (combine get_tids Prim.std_types) @ (combine get_tids Prim.std_params) |> List.to_seq |> Hashtbl.of_seq in
  let vars      = combine get_vids Prim.std_vars |> List.to_seq |> Hashtbl.of_seq in
  let symbols   = { types; vars } in
  let local     = List.combine std_tnames (get_tids Prim.std_types) in
  let env       = { parent = None; curr = List.combine std_vnames (get_vids Prim.std_vars) } in
  let ctx       = { symbols; local; env; file = m.file; errors = [] } in
  let m         = resolve_module m ctx in
  m, ctx