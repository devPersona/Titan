open CppAst

type ctx = {
  mutable out: out_channel;
  mutable indent: int;
}


let wrap_with wrapper text = String.make 1 (wrapper.[0]) ^ text ^ String.make 1 (wrapper.[1])
let wrap_paren    = wrap_with "()"
let wrap_brace    = wrap_with "{}"
let wrap_bracket  = wrap_with "[]"
let wrap_abracket = wrap_with "<>"
let wrap_quotes   = wrap_with "''"
let wrap_dquotes  = wrap_with "\"\""

let emit_spaces n = String.make n  ' '
let emit_nls    n = String.make n '\n'
let emit_tabs   n = String.make n '\t'
let emit_space    = emit_spaces 1
let emit_nl       = emit_nls    1
let emit_tab      = emit_tabs   1

let out text ctx =
  Out_channel.output_string ctx.out text
let out_spaces n = out (emit_spaces n)
let out_nls    n = out (emit_nls    n)
let out_tabs   n = out (emit_tabs   n)
let out_space    = out_spaces 1
let out_nl       = out_nls    1
let out_tab      = out_tabs   1


let inc_indent ctx =
  ctx.indent <- ctx.indent + 1
let dec_indent ctx =
  ctx.indent <- ctx.indent - 1
let get_indent ctx =
  String.make ctx.indent '\t'

let max_line_len str =
  String.length str > 150

let concat_with sep func list ctx = String.concat sep (List.map (fun i -> func i ctx) list |> List.filter (fun s -> s <> ""))
let concat func list ctx = concat_with ", " func list ctx

let ttn_header = { path = "titan.h"; std = false }
let tuple        = "ttn::tuple"
let func         = "ttn::lambda"
let never        = "ttn::never"
let tuple_access = "ttn::get"
let apply        = "ttn::apply"




let rec emit_lit l =
  match l with
  | Ast.LInt    i -> string_of_int   i
  | Ast.LFloat  f -> string_of_float f ^ if float_of_int (int_of_float f) = f then "0" else ""
  | Ast.LBool   b -> string_of_bool  b
  | Ast.LString s -> emit_string s
and emit_string s =
  let buf = Buffer.create 8 in
  let rec loop chars =
    match chars with
    | []           -> wrap_dquotes (Buffer.contents buf)
    | '\n' :: rest -> Buffer.add_string buf "\\n";  loop rest
    | '\t' :: rest -> Buffer.add_string buf "\\t";  loop rest
    | '"'  :: rest -> Buffer.add_string buf "\\\""; loop rest
    | '\\' :: rest -> Buffer.add_string buf "\\\\"; loop rest
    | c    :: rest -> Buffer.add_char buf c; loop rest
  in s |> String.to_seq |> List.of_seq |> loop

let emit_op op = Token.string_of_op op


let rec emit_type t ctx =
  match t with
  | CppTAuto           -> "auto"
  | CppTDeclT e        -> "decltype" ^ wrap_paren (emit_expr e ctx)
  | CppTDeclTAuto      -> "decltype" ^ wrap_paren "auto"
  | CppTRef   t        -> emit_type t ctx ^ "&"
  | CppTPtr   t        -> emit_type t ctx ^ "*"
  | CppTName  n        -> n
  | CppTGeneric (n, a) -> n ^ wrap_abracket (concat emit_type a ctx)
  | CppTTuple types    -> tuple ^ wrap_abracket (concat emit_type types ctx)
  | CppTFunc (a, r)    -> func  ^ wrap_abracket (emit_type r ctx ^ wrap_paren (concat emit_type a ctx))
  | CppTUnit           -> ""


and emit_expr e ctx =
  match e with
  | CppEEmpty               -> ""
  | CppELit     l           -> emit_lit l
  | CppEVar     n           -> n
  | CppEBinOp  (e1, op, e2) -> (emit_expr e1 ctx ^ emit_space ^ emit_op op ^ emit_space ^ emit_expr e2 ctx)
  | CppELUnOp  (op,      e) -> emit_op op ^ emit_expr e ctx
  | CppETri    (c,  t,  e ) -> (emit_expr c ctx ^ " ? " ^ emit_expr t ctx ^ " : " ^ emit_expr e ctx)
  | CppETuple  ([x],     _) -> wrap_paren (emit_expr x ctx)
  | CppETuple  (exprs,   t) -> emit_type t ctx ^ wrap_brace   (concat emit_expr exprs ctx)
  | CppECall   (t,  g,   a) -> emit_expr t ctx ^ (if g <> [] then wrap_abracket (concat emit_type g ctx) else "") ^ wrap_paren (concat emit_expr a ctx)
  | CppEIndex  (t,       i) -> emit_expr t ctx ^ wrap_bracket (concat emit_expr i     ctx)
  | CppELambda info         -> emit_lambda info ctx
  | CppEBlock  stmts        -> wrap_paren (emit_block stmts ctx)
  | CppECast   (t, e)       -> wrap_paren (emit_type t ctx) ^ emit_expr e ctx
  | CppESCast  (t, e)       -> "static_cast" ^ wrap_abracket (emit_type t ctx) ^ wrap_paren (emit_expr e ctx)
  | CppERCast  (t, e)       -> "reinterpret_cast" ^ wrap_abracket (emit_type t ctx) ^ wrap_paren (emit_expr e ctx)
  | CppEReturn (e, t)       -> "return" ^ (if e <> CppEEmpty then emit_space ^ emit_expr e ctx else "") ^ "; " ^ never ^ wrap_abracket (emit_type t ctx) ^ wrap_paren "" ^ ";" |> wrap_brace |> wrap_paren
  | CppETupleAcc (t, n)     -> tuple_access ^ wrap_abracket (string_of_int n) ^ wrap_paren (emit_expr t ctx)
  | CppESizeOf t            -> "sizeof" ^ wrap_paren (emit_type t ctx)


and emit_decl typ name ctx =
  emit_type typ ctx ^ emit_space ^ name
and emit_param (p:param) =
  emit_decl p.typ p.name
and emit_block stmts ctx =
  match stmts with
  | []  -> "{}"
  | [x] -> "{ " ^ emit_stmt x ctx ^ " }"
  | _   -> "{" ^ emit_nl ^ begin
      inc_indent ctx;
      let s = get_indent ctx ^ concat_with (emit_nl ^ get_indent ctx) emit_stmt stmts ctx in
      dec_indent ctx;
      s
    end ^ emit_nl ^ get_indent ctx ^ "}"


and emit_lambda info ctx =
  wrap_bracket "&" ^ wrap_paren (concat emit_param info.params ctx) ^ emit_space ^ begin
    match info.ret with
    | CppTDeclTAuto -> "-> decltype(auto)" ^ emit_space
    | _             -> ""
  end ^ emit_block info.body ctx


and emit_stmt s ctx =
  match s with
  | CppSExpr CppEEmpty -> ""
  | CppSExpr      e    -> emit_expr e ctx ^ ";"
  | CppSIf (c, t, e)   -> emit_if c t e ctx
  | CppSReturn    e    -> "return" ^ (if e <> CppEEmpty then emit_space ^ emit_expr e ctx else "") ^ ";"
  | CppSDecl   info    -> emit_decl info.typ info.name ctx ^ (match info.value with | CppEEmpty -> "" | _ -> " = " ^ emit_expr info.value ctx) ^ ";"
  | CppSBlock stmts    -> emit_block stmts ctx
  | CppSWhile (c, b)   -> "while " ^ wrap_paren (emit_expr c ctx) ^ emit_space ^ emit_stmt b ctx

and emit_if c t e ctx =
  "if " ^ wrap_paren (emit_expr c ctx) ^ emit_space ^ emit_stmt t ctx ^
  match e with
  | CppSExpr CppEEmpty -> ""
  | _                  -> " else " ^ emit_stmt e ctx

let emit_template params =
  if params = [] then "" else
  let rec loop p acc =
    match p with
    | [] -> "template" ^ wrap_abracket (String.concat ", " (List.rev acc))
    | CppGPTypename name :: rest -> loop rest (("typename " ^ name) :: acc)
  in loop params []

let emit_item i ctx =
  match i with
  | CppIVar { name; typ; value } ->
    emit_decl typ name ctx ^ (match value with | CppEEmpty -> "" | _ -> " = " ^ emit_expr value ctx) ^ ";"
  | CppIFunc { name; ret; generics; params; body } ->
    emit_template generics ^ (if generics <> [] then emit_nl else "") ^
    emit_decl ret name ctx ^ wrap_paren (concat emit_param params ctx) ^ emit_space ^ emit_block body ctx

let emit_include header ctx =
  "#include" ^ (if header.std then wrap_abracket else wrap_dquotes) header.path
let emit_includes headers ctx =
  out (concat_with "\n" emit_include (ttn_header :: headers) ctx) ctx

let out_protype ret name params ctx =
  out (emit_decl ret name ctx) ctx;
  out (wrap_paren (concat emit_param params ctx)) ctx;
  out ";" ctx

let emit_prototypes items ctx =
  let rec loop i =
    match i with
    | [] -> ()
    | CppIVar _ :: rest -> loop rest
    | CppIFunc { name; ret; generics; params; _ } :: rest ->
      out (emit_template generics) ctx;
      if generics <> [] then out_space ctx;
      out_protype ret name params ctx;
      out_nl ctx;
      loop rest
  in loop items

let emit_module m =
  Out_channel.with_open_text "out.cpp" (fun oc ->
    let ctx = { out = oc; indent = 0 } in
    emit_includes m.headers ctx;
    out_nls 3 ctx;
    out "namespace " ctx; out (Filename.chop_extension m.name) ctx; out " {" ctx;
    out_nls 2 ctx;
    emit_prototypes m.items ctx;
    if List.exists (function CppIFunc _ -> true | _ -> false) m.items then out_nls 2 ctx;
    out (concat_with (emit_nls 2) emit_item m.items ctx) ctx;
    out_nls 3 ctx;
    out "}" ctx;
    if m.main <> None then (out_nls 3 ctx; out (emit_item (Option.get m.main) ctx) ctx);
    out_nl ctx
  )


let emit m =
  emit_module m