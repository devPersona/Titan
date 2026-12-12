(* file object *)
type t = {
  id:                      int;
  name:                 string;
  source:               string;
  newlines: Pos.t array Lazy.t;
}

let tab_size = 4

let line_start = 1
let col_start  = 1

let compute_nl source =
  let nl = ref [] in
  String.iteri (fun i c -> if c = '\n' then nl := i :: !nl) source;
  !nl |> List.rev |> Array.of_list

let make name = 
  let source = In_channel.with_open_text name In_channel.input_all in
  { id = Id.modul(); name; source; newlines = lazy (compute_nl source) }

let line_col file pos =
  let nls = Lazy.force file.newlines in
  let len = Array.length nls in
  let rec loop i =
    if i < len && nls.(i) < pos then
      loop (i + 1)
    else
      i
  in
  let line = loop 0 in
  let col = if line = 0 then pos else pos - (nls.(line - 1)) - 1 in
  (line + line_start, col + col_start)
let to_modulename file =
  Filename.chop_extension file.name |> String.split_on_char '/'