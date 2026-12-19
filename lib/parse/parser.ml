open Ast
open Token

type ctx = {
  file:         File.t;
  mutable span: Span.t;
}


let ss_ctx ctx span =
  let old = ctx.span in
  ctx.span <- span;
  fun () -> ctx.span <- old

let wrap span func tokens ctx =
  let res = ss_ctx ctx span in
  let ret = func tokens ctx in
  res(); ret

let span_join span ctx =
  Span.join ctx.span span

let fail kind s ctx = Err.fail_in kind (Loc.make ctx.file s)

let pack_expr  expr span = { expr; span; attrs = [] }
let pack_binop e1 op e2  = pack_expr (EBinOp (e1, op, e2)) (Span.join e1.span e2.span)
let pack_lunop    op e s = pack_expr (ELUnOp (op, e)) (Span.join s e.span)
let pack_runop e  op   s = pack_expr (ERUnOp (e, op)) (Span.join e.span s)
let pack_param n t  span = { param = PName (n, t); span }

let curr_token tokens = List.hd tokens
let curr_span  tokens = curr_token tokens |> snd



let rec consume_semicols tokens =
  match tokens with
  | (Punc SemiCol, _) :: rest -> consume_semicols rest
  | _                         -> tokens

let rec needs_semicol expr =
  match expr.expr with
  | EBlock  _         -> false
  | EBinOp  (_, _, e) -> needs_semicol e
  | EIf     (_, t, e) -> needs_semicol (if e.expr = EEmpty then t else e)
  | EWhile  (_,    b) -> needs_semicol b 
  | EDecl   (_, _, v) -> needs_semicol v
  | ELambda (_, _, b) -> needs_semicol b
  | EReturn e         -> needs_semicol e
  | _                 -> true

let assert_semicol expr tokens ctx =
  let semicol, rest = 
    match tokens with
    | (Punc SemiCol, _) :: rest -> true,  consume_semicols rest
    | _                         -> false, tokens
  in
  Err.assert_in ((not (needs_semicol expr)) || semicol) (Missing "';'") (Loc.make ctx.file (Span.stop expr.span));
  rest

let expr_start (t, _) =
  match t with
  | Lit _ | Ident _
  | Punc LParen 
  | Kw Func | Kw Ret | Kw Var | Kw While
  | Op Not | Op Mul | Op BAnd            -> true
  | _                                    -> false

let valid_generic_args ((t, _) as token) =
  match t with
  | Punc LParen -> true
  | _           -> not (expr_start token)



let parse_name ?(err = Err.Expected "identifier") tokens ctx =
  match tokens with
  | (Ident name, span) :: rest -> { name; span },rest
  | (_,          span) :: _    -> fail err span ctx
  | _                          -> assert false




let rec parse_type tokens ctx =
  parse_arrow tokens ctx
and parse_arrow tokens ctx =
  let left, rest = parse_type_postfix tokens ctx in
  match rest with
  | (Punc RArrow, _) :: rest -> let right, rest = parse_type_postfix rest ctx in TFunc (left, right), rest
  | _                        -> left, rest
and parse_type_postfix tokens ctx =
  let left, rest = parse_type_leaf tokens ctx in
  match rest with
  | (Op Mul, s) :: rest -> ctx.span <- s; TGeneric ({ name = "Ptr"; span = s }, [left]), rest
  | _                   -> left, rest
and parse_type_leaf tokens ctx =
  match tokens with
  | (Ident  name, _) :: (Op Lt, s) :: rest -> parse_generic (parse_name tokens ctx |> fst) rest ctx
  | (Ident  name, s)               :: rest -> ctx.span <- s; TName (parse_name tokens ctx |> fst), rest
  | (Punc LParen, s)               :: rest -> parse_type_tuple rest ctx
  | (_,           s)               :: _    -> fail (Expected "type") s ctx
  | _                                      -> assert false
and parse_type_tuple tokens ctx =
  match tokens with
  | (Punc RParen, s) :: rest -> ctx.span <- s; TUnit, rest
  | _                        ->
    let first, rest = parse_type tokens ctx in
    let rec loop t acc =
      match t with
      | (Punc RParen, s) :: rest -> ctx.span <- s; List.rev acc, rest
      | (Punc Comma,  s) :: rest -> let t, rest = parse_type rest ctx in loop rest (t :: acc)
      | (_,           s) :: _    -> fail (Expected "',' or ')'") s ctx
      | _                        -> assert false
    in
    match loop rest [first] with
    | [x],   rest -> x, rest
    | types, rest -> TTuple types, rest
and parse_generic name tokens ctx =
  match tokens with
  | (Op Gt, s) :: rest -> fail (Msg "Empty type arguments are not allowed") s ctx
  | _                  ->
    let first, rest = parse_type tokens ctx in
    let rec loop t acc =
      match t with
      | (Op      Gt,  s) :: rest -> ctx.span <- s; List.rev acc, rest
      | (Punc Comma,  s) :: rest -> let t, rest = parse_type rest ctx in loop rest (t :: acc)
      | (_,           s) :: _    -> fail (Expected "',' or ')'") s ctx
      | _                        -> assert false
    in
    let args, rest = loop rest [first] in
    TGeneric (name, args), rest










let rec parse_expr tokens ctx =
  let attrs, rest = get_attrs tokens ctx in
  let expr, rest = parse_asg rest ctx in
  { expr with attrs }, rest

and parse_asg tokens ctx: expr * token list =
  let left, rest = parse_tri tokens ctx in
  let rec loop t e1 =
    match t with
    | (Op Asg, _) :: rest -> let e2, rest = parse_asg rest ctx in loop rest (pack_binop e1 Asg e2)
    | _                   -> e1, t
  in loop rest left

and parse_tri tokens ctx =
  let left, rest = parse_or tokens ctx in
  match rest with
  | (Punc QMark, _) :: rest -> begin
    let tru, rest = parse_expr rest ctx in
    match rest with
    | (Punc Col, _) :: rest -> let els, rest = parse_expr rest ctx in pack_expr (EIf (left, tru, els)) (Span.join left.span els.span), rest
    | (_,        s) :: rest -> fail (Expected "':'") (Span.stop tru.span) ctx
    | _                     -> assert false
  end
  | _ -> left, rest

and parse_or tokens ctx =
  let left, rest = parse_and tokens ctx in
  let rec loop t e1 =
    match t with
    | (Op Or,  _) :: rest -> let e2, rest = parse_and rest ctx in loop rest (pack_binop e1 Or e2)
    | _                   -> e1, t
  in loop rest left

and parse_and tokens ctx =
  let left, rest = parse_eq tokens ctx in
  let rec loop t e1 =
    match t with
    | (Op And,  _) :: rest -> let e2, rest = parse_eq rest ctx in loop rest (pack_binop e1 And e2)
    | _                   -> e1, t
  in loop rest left

and parse_eq tokens ctx =
  let left, rest = parse_rel tokens ctx in
  let rec loop t e1 =
    match t with
    | (Op Eq,  _) :: rest -> let e2, rest = parse_rel rest ctx in loop rest (pack_binop e1 Eq  e2)
    | (Op Neq, _) :: rest -> let e2, rest = parse_rel rest ctx in loop rest (pack_binop e1 Neq e2)
    | _                   -> e1, t
  in loop rest left

and parse_rel tokens ctx =
  let left, rest = parse_add tokens ctx in
  let rec loop t e1 =
    match t with
    | (Op Gt, _) :: rest -> let e2, rest = parse_add rest ctx in loop rest (pack_binop e1 Gt e2)
    | (Op Lt, _) :: rest -> let e2, rest = parse_add rest ctx in loop rest (pack_binop e1 Lt e2)
    | (Op Ge, _) :: rest -> let e2, rest = parse_add rest ctx in loop rest (pack_binop e1 Ge e2)
    | (Op Le, _) :: rest -> let e2, rest = parse_add rest ctx in loop rest (pack_binop e1 Le e2)
    | _                  -> e1, t
  in loop rest left

and parse_add tokens ctx =
  let left, rest = parse_mul tokens ctx in
  let rec loop t e1 =
    match t with
    | (Op Add, _) :: rest -> let e2, rest = parse_mul rest ctx in loop rest (pack_binop e1 Add e2)
    | (Op Sub, _) :: rest -> let e2, rest = parse_mul rest ctx in loop rest (pack_binop e1 Sub e2)
    | _                   -> e1, t
  in loop rest left

and parse_mul tokens ctx =
  let left, rest = parse_prefix tokens ctx in
  let rec loop t e1 =
    match t with
    | (Op Mul, _) :: rest -> let e2, rest = parse_prefix rest ctx in loop rest (pack_binop e1 Mul e2)
    | (Op Div, _) :: rest -> let e2, rest = parse_prefix rest ctx in loop rest (pack_binop e1 Div e2)
    | (Op Mod, _) :: rest -> let e2, rest = parse_prefix rest ctx in loop rest (pack_binop e1 Mod e2)
    | _                   -> e1, t
  in loop rest left

and parse_prefix tokens ctx =
  match tokens with
  | (Op BAnd, s) :: rest -> let e, rest = parse_postfix rest ctx in pack_lunop BAnd e s, rest
  | (Op  Mul, s) :: rest -> let e, rest = parse_postfix rest ctx in pack_lunop Mul  e s, rest
  | (Op  Not, s) :: rest -> let e, rest = parse_postfix rest ctx in pack_lunop Not  e s, rest
  | (Op  Sub, s) :: rest -> let e, rest = parse_postfix rest ctx in pack_lunop Sub  e s, rest
  | _                    -> parse_postfix tokens ctx

and parse_postfix tokens ctx = 
  let left, rest = parse_primary tokens ctx in
  let rec loop t left =
    match t with
    | (Op         Lt, _) :: rest -> let e, rest = parse_generic_opt left rest ctx in if e = None then left, t else loop rest (Option.get e)
    | (Punc   LParen, _) :: rest -> let e, rest = parse_call        left rest ctx in loop rest e
    | (Punc LBracket, _) :: rest -> let e, rest = parse_index       left rest ctx in loop rest e
    | _                          -> left, t
  in loop rest left

and parse_primary tokens ctx =
  match tokens with
  | (Lit         l, s) :: rest -> pack_expr (ELit l) s, rest
  | (Ident       n, s) :: rest -> pack_expr (EVar n) s, rest
  | (Punc   LParen, s) :: rest -> let prim, rest = parse_tuple  rest   ctx in { prim with span = Span.join s prim.span }, rest
  | (Punc LBracket, s) :: rest -> let prim, rest = parse_array  rest   ctx in { prim with span = Span.join s prim.span }, rest
  | (Punc   LBrace, s) :: rest -> let prim, rest = parse_block  rest   ctx in { prim with span = Span.join s prim.span }, rest
  | (Kw        Var, s) :: rest -> let prim, rest = parse_decl   rest   ctx in { prim with span = Span.join s prim.span }, rest
  | (Kw       Func, s) :: rest -> let prim, rest = parse_lambda rest   ctx in { prim with span = Span.join s prim.span }, rest
  | (Kw        Ret, s) :: rest -> let prim, rest = parse_ret    rest s ctx in { prim with span = Span.join s prim.span }, rest
  | (Kw         If, s) :: rest -> let prim, rest = parse_if     rest   ctx in { prim with span = Span.join s prim.span }, rest
  | (Kw      While, s) :: rest -> let prim, rest = parse_while  rest   ctx in { prim with span = Span.join s prim.span }, rest
  | (_,             s) :: rest -> fail (Expected "expression") s ctx
  | _                          -> assert false


and parse_generic_arg_opt tokens ctx =
  match tokens with
  | ((Op Gt | Punc Comma), s) :: rest -> fail (Expected "type argument") s ctx
  | _                  ->
    let a = try Some (parse_type tokens ctx) with Err.Error _ -> None in
    match a with
    | Some (t, rest) -> Some (Id.none, t), rest
    | None           -> None, tokens

and parse_generic_arg tokens ctx =
  match parse_generic_arg_opt tokens ctx with
  | Some a, rest -> a, rest
  | None,   _    -> fail (Expected "type parameter") (curr_span tokens) ctx

and parse_generic_args_opt tokens ctx =
  let rec loop t acc =
    match t with
    | (Punc Comma, _) :: rest -> let a, rest = parse_generic_arg_opt rest ctx in if a = None then None, t else loop rest ((Option.get a) :: acc)
    | (Op      Gt, s) :: rest -> Some (List.rev acc, s), rest
    | _                       -> None, t
  in
  let args, rest =
    match parse_generic_arg_opt tokens ctx with
    | Some a, rest -> loop rest [a]
    | None, tokens -> None, tokens
  in if args = None then None, tokens else 
  if not (valid_generic_args (curr_token rest)) then None, tokens else
  let args, s = Option.get args in
  ctx.span <- s; Some args, rest

and parse_generic_opt left tokens ctx =
match parse_generic_args_opt tokens ctx with
| Some a, rest -> Some (pack_expr (EGeneric (left, a)) (span_join left.span ctx)), rest
| None, _      -> None, tokens

and parse_call target tokens ctx =
  match tokens with
  | (Punc RParen, s) :: rest -> pack_expr (ECall (target, pack_expr EEmpty (Span.join target.span s))) (Span.join target.span s), rest
  | _                        -> let args, rest = parse_tuple tokens ctx in pack_expr (ECall (target, args)) (Span.join target.span args.span), rest

and parse_generic target tokens ctx =
  match tokens with
  | (Op Gt, s) :: rest -> fail (Msg "Empty type arguments are not allowed") s ctx
  | _               ->
    let first, rest = parse_type tokens ctx in
    let rec loop t acc =
      match t with
      | (Op      Gt, s) :: rest -> ctx.span <- s; List.rev acc, rest
      | (Punc Comma, _) :: rest -> let typ, rest = parse_type rest ctx in loop rest ((Id.none, typ) :: acc)
      | (_,          s) :: rest -> fail (Msg "Expected , or _") s ctx
      | _                       -> assert false
    in
    let args, rest = loop rest [(Id.none, first)] in
    pack_expr (EGeneric (target, args)) (span_join target.span ctx), rest

and parse_index target tokens ctx =
  let arr, rest = parse_array tokens ctx in
  let args = match arr.expr with EArray exprs -> exprs | _ -> assert false in
  pack_expr (EIndex (target, args)) (Span.join target.span arr.span), rest


and parse_tuple tokens ctx:expr * token list =
  let first, rest = parse_expr tokens ctx in
  let rec loop t acc =
    match t with
    | (Punc RParen, s) :: rest -> List.rev acc, s, rest
    | (Punc Comma,  s) :: rest -> let expr, rest = parse_expr rest ctx in loop rest (expr :: acc)
	  |[(EOF,         s)]        -> fail (Missing "')'") s ctx
    | (_,           s) :: rest -> fail (Expected "')' or ','") s ctx
    | _                        -> assert false
  in 
  let exprs, s, rest = loop rest [first] in
  pack_expr (ETuple exprs) s, rest

and parse_array tokens ctx:expr * token list =
  match tokens with
  | (Punc RBracket, s) :: rest -> pack_expr (EArray []) s, rest
  | _                          ->
    let first, rest = parse_expr tokens ctx in
    let rec loop t acc =
      match t with
      | (Punc RBracket, s) :: rest -> List.rev acc, s, rest
      | (Punc Comma,    s) :: rest -> let expr, rest = parse_expr rest ctx in loop rest (expr :: acc)
      |[(EOF,           s)]        -> fail (Missing "']'") s ctx
      | (_,             s) :: rest -> fail (Expected "']' or ','") s ctx
      | _                        -> assert false
    in 
    let exprs, s, rest = loop rest [first] in
    pack_expr (EArray exprs) s, rest

and parse_block tokens ctx:expr * token list = 
  let rec loop t acc =
    match t with
    | (Punc RBrace, s) :: rest -> pack_expr (EBlock (List.rev acc)) s, rest
    |[(EOF,         s)]        -> fail (Missing "'}'") s ctx
    | _                        -> let stmt, rest = parse_stmt t ctx in loop rest (stmt :: acc)
  in loop tokens []

and parse_decl tokens ctx:expr * token list =
  let name,   rest = parse_name       tokens ctx in
  let params, rest = get_generic_params rest ctx in
  let t,      rest = get_type           rest ctx in
  let value,  rest = get_asg            rest ctx in
  let s =
    match t, params, value.expr with
    | TUnknown, [], EEmpty -> name.span
    | _,         _, EEmpty -> ctx.span
    | _,         _, _      -> value.span
  in
  let t = if params = [] then t else TPoly (params, t) in
  pack_expr (EDecl (name, t, value)) s, rest

and parse_lambda tokens ctx:expr * token list =
  match tokens with
  | (Ident name, s) :: _ -> parse_func tokens ctx
  | _                    -> parse_lambda_body tokens ctx

and parse_ret tokens s ctx: expr * token list =
  let e, rest = 
    match expr_start (curr_token tokens) with
    | true  -> parse_expr tokens ctx
    | false -> pack_expr EEmpty s, tokens
  in
  pack_expr (EReturn e) (Span.join s e.span), rest

and parse_if tokens ctx:expr * token list =
  let c, rest =
    match tokens with
    | (Punc LParen, _) :: rest -> parse_expr rest ctx
    | (_,           s) :: _    -> fail (Expected "'('") s ctx
    | _                        -> assert false
  in
  match rest with
  | (Punc RParen, _) :: rest ->
    let t, rest = parse_expr rest ctx in
    let e, rest =
      match consume_semicols rest with
      | (Kw Else, _) :: rest -> parse_expr rest ctx
      | _                    -> pack_expr EEmpty (Span.stop t.span), rest
    in
    pack_expr (EIf (c, t, e)) e.span, rest
  | _ -> fail (Expected "')'") (Span.stop c.span) ctx

and parse_while tokens ctx:expr * token list =
  match tokens with
  | (Punc LParen, _) :: rest ->
    let c, rest = parse_expr rest ctx in begin
      match rest with
      | (Punc RParen, _) :: rest -> let b, rest = parse_expr rest ctx in pack_expr (EWhile (c, b)) b.span, rest
      | (_,           s) :: _    -> fail (Expected "'('") s ctx
      | _                        -> assert false
    end
  | (_,           s) :: _    -> fail (Expected "'('") s ctx
  | _                        -> assert false
  

and parse_func tokens ctx =
  let name,   rest = parse_name ~err:(Err.Expected "function name") tokens ctx in
  let lambda, rest = parse_lambda_body rest ctx in
  let typ = match lambda.expr with ELambda (_, t, _) -> t | _ -> assert false in
  pack_expr (EDecl (name, typ, lambda)) lambda.span, rest

and parse_lambda_body tokens ctx =
  match tokens with
  | (Punc LParen, _) :: tokens ->
    let span = ctx.span in
    let params, rest = parse_params tokens ctx in
    let ret,    rest = get_type     rest   ctx in
    (* Err.assert_in (ret <> TUnknown) (Missing "function return type") (Loc.make ctx.file (Span.stop ctx.span)); *)
    let body, rest = 
      match rest with
      | (Punc SemiCol, _) :: _ -> pack_expr EEmpty ctx.span, rest
      | _                      -> parse_expr rest ctx
    in
    let typ = get_func_type params ret in
    pack_expr (ELambda (params, typ, body)) (Span.join span body.span), rest
  | _ -> fail (Err.Expected "'('") (curr_span tokens) ctx

and parse_params tokens ctx =
  match tokens with
  | (Punc RParen, s) :: rest -> ctx.span <- s; [], rest
  | _                        ->
    let get_one tokens =
      let name, rest = parse_name ~err:(Err.Expected "parameter name") tokens ctx in
      let typ,  rest = get_type rest ctx in
      Err.assert_in (typ <> TUnknown) (Missing "parameter type hint") (Loc.make ctx.file name.span);
      pack_param name typ (span_join name.span ctx), rest
    in
    let rec loop t acc =
      match t with
      | (Punc RParen, s) :: rest -> ctx.span <- s; List.rev acc, rest
      | (Punc Comma,  s) :: rest -> let param, rest = get_one rest in loop rest (param :: acc)
      | (_,           s) :: _    -> fail (Expected "',' or ')'") s ctx
      | _                        -> assert false
    in
    let first, rest = get_one tokens in
    loop rest [first]

and get_func_type params ret =
  let params_t = List.map (fun p -> match p.param with PName (_, t) -> t | _ -> assert false) params in
  match params_t with
  | []  -> TFunc (TUnit,    ret)
  | t   -> TFunc (TTuple t, ret)


and parse_stmt tokens ctx =
  let expr, rest = parse_expr tokens ctx in
  let rest = assert_semicol expr rest ctx in
  { stmt = SExpr expr; span = expr.span }, rest








and get_type tokens ctx =
  match tokens with
  | (Punc Col, _) :: rest -> parse_type rest ctx
  | _                     -> TUnknown, tokens 

and get_asg tokens ctx =
  match tokens with
  | (Op Asg, _) :: rest -> parse_expr rest ctx
  | _                   -> pack_expr EEmpty (Span.of_pos ctx.span.e), tokens

and get_generic_params tokens ctx =
  match tokens with
  | (Op Lt, _) :: rest -> 
    let first, rest = parse_generic_param rest ctx in
    let rec loop t acc =
      match t with
      | (Op      Gt, s) :: rest -> ctx.span <- s; List.rev acc, rest
      | (Punc Comma, _) :: rest -> let param, rest = parse_generic_param rest ctx in loop rest (param :: acc)
      | (_,          s) :: _    -> fail (Expected "'>' or ','") s ctx
      | _                       -> assert false
    in loop rest [first]
  | _ -> [], tokens 
and parse_generic_param tokens ctx = 
  match tokens with
  | (Ident name, _) :: _ -> let name, rest = parse_name tokens ctx in GPName name, rest
  | (_,          s) :: _ -> fail (Expected "identifier") s ctx
  | _                    -> assert false

and get_attrs tokens ctx =
  let rec loop t acc =
    match t with
    | (Kw  Extern, s) :: rest -> loop rest (Attr.make AttrExtern s :: acc)
    | (Punc AtCol, s) :: rest -> let meta, rest = parse_meta rest s ctx in loop rest (meta :: acc)
    | _                       -> List.rev acc, t
  in loop tokens []

and parse_meta tokens span ctx = 
  let name, rest = parse_name ~err:(Expected "attribute name") tokens ctx in
  match rest with
  | (Punc LParen, _) :: (Punc RParen, s) :: rest -> Attr.make (AttrMeta (name, [])) (Span.join span s), rest
  | (Punc LParen, _) :: rest ->
    let rec loop t acc =
      match t with
      | (Punc RParen, s) :: rest -> Attr.make (AttrMeta (name, List.rev acc)) (Span.join span s), rest
      | (Punc Comma,  _) :: rest -> let arg, rest = parse_meta_arg rest ctx in loop rest (arg :: acc)
      | (_,           s) :: _    -> fail (Expected "',' or ')'") s ctx
      | _                        -> assert false
    in let first, rest = parse_meta_arg rest ctx in
    loop rest [first]
  | _ -> Attr.make (AttrMeta (name, [])) (Span.join span name.span), rest

and parse_meta_arg tokens ctx =
  match tokens with
  | _ -> let expr, rest = parse_expr tokens ctx in { arg = MAExpr expr; span = expr.span }, rest






let parse_global_var tokens ctx =
  let decl, rest = parse_decl tokens ctx in
  let n, t, v =
    match decl.expr with
    | EDecl (n, t, v) -> n, t, v
    | _               -> assert false
  in { item = IVar (n, t, v); span = decl.span; id = Id.none; attrs = [] }, assert_semicol v rest ctx

let parse_global_func tokens ctx =
  let name,   rest = parse_name tokens       ctx in
  let params, rest = get_generic_params rest ctx in
  let lambda, rest = parse_lambda_body  rest ctx in
  let p, t, b =
    match lambda.expr with
    | ELambda (p, t, b) -> p, t, b
    | _                 -> assert false
  in
  let t = if params <> [] then TPoly (params, t) else t in
  { item = IFunc (name, p, t, b); span = lambda.span; id = Id.none; attrs = [] }, assert_semicol b rest ctx


let parse_item tokens ctx =
  let attrs, rest = get_attrs tokens ctx in
  match rest with
  | (Kw Var,  s) :: rest -> let glob, rest = parse_global_var  rest ctx in { glob with span = Span.join s glob.span; attrs }, rest
  | (Kw Func, s) :: rest -> let glob, rest = parse_global_func rest ctx in { glob with span = Span.join s glob.span; attrs }, rest
  | (_,       s) :: _    -> fail (Expected "declaration") s ctx
  | _ -> assert false

let parse_module tokens entry ctx:modul =
  let rec loop t acc =
    match t with
    |[(EOF,     _)]        -> acc |> List.rev
    | _                    -> let i, rest = parse_item t ctx in loop rest (i :: acc)
  in 
  let items = loop tokens [] in
  { file = ctx.file; name = File.to_modulename ctx.file; items; entry; main = Id.none }

let parse file =
  let tokens = Lexer.tokenize file |> List.filter (function (Comment _, _) -> false | _ -> true) in
  let m = parse_module tokens true { file; span = Span.of_pos 0 } in 
  m