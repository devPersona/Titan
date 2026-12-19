open Ast
open Token

type ctx = {
  file:     File.t;
  mutable idx: pos;
}

(** Increment the cursor by [n]. *)
let inc_ctx_by ctx n =
  ctx.idx <- ctx.idx + n

(** Increment the cursor by 1. *)
let inc_ctx ctx = 
  inc_ctx_by ctx 1

(** Increment the cursor by [n] and returns the difference. *)
let consume_span_by ctx n =
  let pos = ctx.idx in
  inc_ctx_by ctx n;
  Span.make pos ctx.idx

(** Increment the cursor 1 and returns the difference. *)
let consume_span ctx =
  consume_span_by ctx 1

(** Snapshot the cursor and returns the difference. *)
let ss_pos ctx =
  let pos = ctx.idx in
  fun () -> Span.make pos ctx.idx


let is_wc c =
  match c with
  | ' ' | '\t' | '\n' -> true
  | _                 -> false

let is_alpha c =
  match c with
  | 'A'..'Z' | 'a'..'z' | '_' -> true
  | _                         -> false

let is_num c =
  match c with
  | '0'..'9' -> true
  | _        -> false


let consume_comment chars ctx =
  let buf = Buffer.create 8 in
  let start = consume_span_by ctx 2 in
  let res = ss_pos ctx in
  let rec loop chars =
    match chars with
    | []           -> (Comment (Buffer.contents buf), Span.join start (res())), []
    | '\n' :: rest -> (Comment (Buffer.contents buf), Span.join start (res())), rest
    | head :: rest -> inc_ctx ctx; Buffer.add_char buf head; loop rest
  in loop chars

let consume_comment_block chars ctx =
  let buf = Buffer.create 8 in
  let start = consume_span_by ctx 2 in
  let res = ss_pos ctx in
  let rec loop chars =
    match chars with
    | []                  -> (Comment (Buffer.contents buf), Span.join start (res())), []
    | '*'  :: '/' :: rest -> (Comment (Buffer.contents buf), Span.join start (res())), rest
    | head        :: rest -> inc_ctx ctx; Buffer.add_char buf head; loop rest
  in loop chars


(** Consume an identifier and match it for keyword, returns a token for either one *)
let consume_ident chars ctx =
  let buf = Buffer.create 8 in
  let res = ss_pos ctx in
  let rec loop chars =
    match chars with
    | c :: rest when is_alpha c || is_num c -> Buffer.add_char buf c; inc_ctx ctx; loop rest
    | _                                     -> Buffer.contents buf, res(), chars
  in
  let i, s, rest = loop chars in
  match find_kw_opt i with
  | Some True  -> (Lit (LBool true ), s), rest
  | Some False -> (Lit (LBool false), s), rest
  | Some kw    -> (Kw   kw,           s), rest
  | None       -> (Ident i,           s), rest

(** Consume both ints and flots *)
let consume_num chars ctx =
  let buf = Buffer.create 4 in
  let res = ss_pos ctx in
  let rec loop chars dot =
    match chars with
    | c   :: rest when is_num c -> Buffer.add_char buf c; inc_ctx ctx; loop rest dot
    | '.' :: rest               -> Err.assert_in (not dot) (Invalid "number") (Loc.make ctx.file (res())); (Buffer.add_char buf '.'; inc_ctx ctx; loop rest true)
    | _                         -> Buffer.contents buf, dot, chars
  in
  let num, dot, rest = loop chars false in
  (if dot then (Lit (LFloat (float_of_string num)), res()) else (Lit (LInt (int_of_string num)), res())), rest

(** Consumea string literal, escape characters included *)
let consume_str chars ctx =
  let buf = Buffer.create 8 in
  let res = ss_pos ctx in
  inc_ctx ctx;
  let rec loop chars =
    match chars with
    | '"'          :: rest -> inc_ctx    ctx;   Buffer.contents buf, rest
    | '\\' :: 'n'  :: rest -> inc_ctx_by ctx 2; Buffer.add_char buf '\n'; loop rest
    | '\\' :: 't'  :: rest -> inc_ctx_by ctx 2; Buffer.add_char buf '\t'; loop rest
    | '\\' :: '"'  :: rest -> inc_ctx_by ctx 2; Buffer.add_char buf  '"'; loop rest
    | '\\' :: '\\' :: rest -> inc_ctx_by ctx 2; Buffer.add_char buf '\\'; loop rest
    | c            :: rest -> inc_ctx    ctx;   Buffer.add_char buf c; loop rest
    | []                   -> Err.fail_in (Missing "'\"'") (Loc.make ctx.file (res()))
  in let str, rest = loop chars in
  (Lit (LString str), res()), rest

(** Merge sequential tokens into one *)
let merge tokens =
  let rec loop t acc =
    match t with
    | []                                                            -> List.rev acc
    | (Op   Gt, s1) :: (Op   Asg, s2) :: rest when Span.touch s1 s2 -> loop rest ((Op       Ge, Span.join s1 s2) :: acc)
    | (Op   Lt, s1) :: (Op   Asg, s2) :: rest when Span.touch s1 s2 -> loop rest ((Op       Le, Span.join s1 s2) :: acc)
    | (Op   Gt, s1) :: (Op   Asg, s2) :: rest when Span.touch s1 s2 -> loop rest ((Op       Ge, Span.join s1 s2) :: acc)
    | (Op  Asg, s1) :: (Op   Asg, s2) :: rest when Span.touch s1 s2 -> loop rest ((Op       Eq, Span.join s1 s2) :: acc)
    | (Op  Not, s1) :: (Op   Asg, s2) :: rest when Span.touch s1 s2 -> loop rest ((Op      Neq, Span.join s1 s2) :: acc)
    | (Op  BOr, s1) :: (Op   BOr, s2) :: rest when Span.touch s1 s2 -> loop rest ((Op       Or, Span.join s1 s2) :: acc)
    | (Op BAnd, s1) :: (Op  BAnd, s2) :: rest when Span.touch s1 s2 -> loop rest ((Op      And, Span.join s1 s2) :: acc)
    | (Op  Sub, s1) :: (Op    Gt, s2) :: rest when Span.touch s1 s2 -> loop rest ((Punc RArrow, Span.join s1 s2) :: acc)
    | (Punc At, s1) :: (Punc Col, s2) :: rest when Span.touch s1 s2 -> loop rest ((Punc  AtCol, Span.join s1 s2) :: acc)
    | head                            :: tail                       -> loop tail (head :: acc)
  in loop tokens []

(** Main tokenizer function, takes a context with the file and lexes it *)
let tokenize file =
  let ctx = { file; idx = 0 } in
  let rec loop chars acc =
    match chars with
    | []                                  -> ((EOF, Span.of_pos ctx.idx) :: acc) |> List.rev
    | '/'  :: '/' :: rest                 -> let token, rest = consume_comment        rest ctx  in loop rest (token :: acc)
    | '/'  :: '*' :: rest                 -> let token, rest = consume_comment_block  rest ctx  in loop rest (token :: acc)
    | c           :: rest when is_op    c -> let token = (Op   (find_op   c), consume_span ctx) in loop rest (token :: acc)
    | c           :: rest when is_punc  c -> let token = (Punc (find_punc c), consume_span ctx) in loop rest (token :: acc)
    | c           :: rest when is_alpha c -> let token, rest = consume_ident         chars ctx  in loop rest (token :: acc)
    | c           :: rest when is_num   c -> let token, rest = consume_num           chars ctx  in loop rest (token :: acc)
    | '"'         :: rest                 -> let token, rest = consume_str           rest  ctx  in loop rest (token :: acc)
    | c           :: rest when is_wc    c -> inc_ctx ctx; loop rest acc
    | c           :: rest                 -> Err.fail_in (Msg ("Unrecognized token '" ^ (String.of_char c) ^ "'")) (Loc.make  ctx.file (Span.of_pos ctx.idx))
  in 
  let tokens = loop (file.source |> String.to_seq |> List.of_seq) [] |> merge in
  tokens