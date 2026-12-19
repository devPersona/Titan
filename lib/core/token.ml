open Ast

type t = token

module StringMap = Map.Make(String)
module CharMap = Map.Make(Char)


let op_str_list = [
  (Asg,  "=" );
  (Add,  "+" );
  (Sub,  "-" );
  (Mul,  "*" );
  (Div,  "/" );
  (Mod,  "%" );
  (Not,  "!" );
  (Eq,   "==");
  (Neq,  "!=");
  (Gt,   ">" );
  (Lt,   "<" );
  (Ge,   ">=");
  (Le,   "<=");
  (BAnd, "&" );
  (And,  "&&");
  (BOr,  "|" );
  (Or,   "||");
]
let punc_str_list = [
  (LParen,   "(" );
  (RParen,   ")" );
  (LBracket, "[" );
  (RBracket, "]" );
  (LBrace,   "{" );
  (RBrace,   "}" );
  (Comma,    "," );
  (Col,      ":" );
  (SemiCol,  ";" );
  (RArrow,   "->");
  (QMark,    "?" );
  (At,       "@" );
  (AtCol,    "@:");
]

let kw_str_list = [
  (Var,    "var"     );
  (Func,   "function");
  (Ret,    "return"  );
  (True,   "true"    );
  (False,  "false"   );
  (If,     "if"      );
  (Else,   "else"    );
  (While,  "while"   );
  (Extern, "extern"  );
]

let   op_list =   op_str_list |> List.filter (fun (_, v) -> String.length v = 1) |> List.map (fun (k, v) -> (v.[0], k))
let punc_list = punc_str_list |> List.filter (fun (_, v) -> String.length v = 1) |> List.map (fun (k, v) -> (v.[0], k))
let   kw_list =   kw_str_list                                                    |> List.map (fun (k, v) -> (v,     k))


let   op_map = op_list   |>   CharMap.of_list
let punc_map = punc_list |>   CharMap.of_list
let   kw_map = kw_list   |> StringMap.of_list

let find_op   c =   CharMap.find c op_map
let find_punc c =   CharMap.find c punc_map
let find_kw   i = StringMap.find i kw_map

let find_op_opt   c =   CharMap.find_opt c op_map
let find_punc_opt c =   CharMap.find_opt c punc_map
let find_kw_opt   i = StringMap.find_opt i kw_map

let is_op   c =   CharMap.mem c op_map
let is_punc c =   CharMap.mem c punc_map
let is_kw   i = StringMap.mem i kw_map







let   rev_kw_map =   kw_list |> List.map (fun (k, v) -> (v, k))

let string_of_op  op = op_str_list   |> List.assoc op
let string_of_punc p = punc_str_list |> List.assoc p 
let string_of_kw  kw = rev_kw_map    |> List.assoc kw
