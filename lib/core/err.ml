type t = 
| Err_list    of t list
| Err_in      of t * Loc.t
| Msg         of string
| Missing     of string
| Expected    of string
| Invalid     of string
| Undefined   of string
| Undefined_t of string
| Should_be   of string * string

exception Error of t

let make            kind:t   = kind
let make_in         kind loc = Err_in   (make kind, loc)
let make_list       errs     = Err_list (List.map make errs)
let fail            kind     = raise (Error (make      kind    ))
let fail_in         kind loc = raise (Error (make_in   kind loc))
let fail_list       errs     = raise (Error (make_list errs    ))
let assert'   check kind     = if not check then fail    kind
let assert_in check kind loc = if not check then fail_in kind loc


let print_colored r g b msg =
  Printf.eprintf "\027[38;2;%d;%d;%dm%s\027[0m" r g b msg


let print_snippet k loc = (* TODO: check missing *)
  let (line, col), (eline, ecol) = Loc.line_col loc in
  let err_line = List.nth (String.split_on_char '\n' loc.file.source) (line - File.line_start) |> String.map (function '\t' -> ' ' | c -> c) in
  let len = String.length err_line in
  let c = col - File.col_start in

  Printf.eprintf " %d | %s\n" line err_line;
  
  let e = if line <> eline then len else (ecol - File.col_start) in
  Printf.eprintf " %s | %s" (String.make (line |> string_of_int |> String.length) ' ') (String.make c ' ');
  print_colored 255 0 0 "^";
  if e <> c then print_colored 255 0 0 (String.make (e - c - 1) '~');
  prerr_newline()


let filter_duped list = list |>  List.fold_left (fun acc i -> if List.mem i acc then acc else i :: acc) [] |> List.rev

let rec  handle_err_in e =
  match e with
  | Err_in (k, l) ->
    let (line1, col1), (line2, col2) = Loc.line_col l in
    let line = (if line1 = line2 then string_of_int line1 else (string_of_int line1 ^ "-" ^ string_of_int line2)) in
    let col  = (if col1  = col2  then string_of_int col1  else (string_of_int col1  ^ "-" ^ string_of_int col2 )) in
    print_colored 255 0 0 "Error: ";
    Printf.eprintf "File \"%s\", line %s, col %s: %s.\n" l.file.name line col (handle_err_kind k);
    print_snippet k l;
    (* prerr_newline() *)
  | _ -> assert false

and handle_err_kind err =
  match err with
  | Msg         m    -> m
  | Missing     m    -> "Missing "  ^ m
  | Expected    m    -> "Expected " ^ m
  | Invalid     m    -> "Invalid " ^ m
  | Undefined   m    -> "Undefined identifier '" ^ m ^ "'"
  | Undefined_t m    -> "Undefined type '" ^ m ^ "'"
  | Should_be (e, g) -> g ^ " should be " ^ e
  | _                -> assert false

let handle err =
  begin
    match err with
    | Err_list errs ->
      errs |> filter_duped |> List.iter handle_err_in
    | _  -> handle_err_in err
  end;
  exit 1