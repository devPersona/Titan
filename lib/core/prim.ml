open Ast
open Symbols

let empty_tbl()           = Hashtbl.create 0
let t_of_param p          = TID (p.id, [])
let make_param       name = Symbols.make_type (Id.typ()) name name TKParam [] (empty_tbl()) (empty_tbl()) (empty_tbl()) (empty_tbl()) (empty_tbl()) (Symbols.attrs_default()) 
let prep_conv_list   list = list |> List.map (fun t        -> t,          ImplBuiltin       ) |> List.to_seq |> Hashtbl.of_seq
let   prep_op_list   list = list |> List.map (fun (l, res) -> l, { impl = ImplBuiltin; res }) |> List.to_seq |> Hashtbl.of_seq
let prep_access_list list = list |> List.map (fun (i, res) -> i, { impl = ImplBuiltin; res }) |> List.to_seq |> Hashtbl.of_seq

let   void_name = "Void"
let    int_name = "Int"
let  float_name = "Float"
let   bool_name = "Bool"
let string_name = "String"
let    ptr_name = "Ptr"

let   void_native = "void"
let    int_native = "int"
let  float_native = "float"
let   bool_native = "bool"
let string_native = "ttn::string"
let    ptr_native = ""


let   void_id = Id.typ()
let    int_id = Id.typ()
let  float_id = Id.typ()
let   bool_id = Id.typ()
let string_id = Id.typ()
let    ptr_id = Id.typ()

let ptr_param_t = make_param "T"

let   void_params = []
let    int_params = []
let  float_params = []
let   bool_params = []
let string_params = []
let    ptr_params = [TPTypename ptr_param_t.id]

let   void_t = TID (  void_id, [])
let    int_t = TID (   int_id, [])
let  float_t = TID ( float_id, [])
let   bool_t = TID (  bool_id, [])
let string_t = TID (string_id, [])
let  ptr_t a = TID (   ptr_id, [(ptr_param_t.id, a)])


let  void_to    = prep_conv_list []
let  void_from  = prep_conv_list []

let  int_to     = prep_conv_list [ float_t ]
let  int_from   = prep_conv_list []

let  float_to   = prep_conv_list []
let  float_from = prep_conv_list []

let   bool_to   = prep_conv_list [ int_t; float_t ]
let   bool_from = prep_conv_list [ int_t; float_t ]

let string_to   = prep_conv_list []
let string_from = prep_conv_list []

let    ptr_to   = prep_conv_list [ ptr_t void_t ]
let    ptr_from = prep_conv_list [ ptr_t void_t ]



let rank t =
  match t with
  | t when t =  bool_t -> 1
  | t when t =   int_t -> 2
  | t when t = float_t -> 3
  | _                  -> 0
let promote t1 t2 = if rank t1 >= rank t2 then t1 else t2

let gen_ops left ops rights =
  let res o t =
    match o with
    | Div -> promote float_t (promote left t)
    | _   -> promote left t
  in
  List.map (fun o ->
    List.map (fun t -> ((o, t), res o t)) rights
  ) ops |> List.flatten

let gen_rel ops rights res =
  List.map (fun o ->
    List.map (fun r -> ((o, r), res)) rights
  ) ops |> List.flatten


let gen_sign ops t =
  let res = if promote t int_t = int_t then int_t else t in
  List.map (fun op -> (op, TUnit), res) ops


let   void_ops = []
|> prep_op_list 

let    int_ops =
gen_ops int_t [Add; Sub; Mul; Div] [bool_t; int_t; float_t]        @
gen_rel  [Gt; Lt; Ge; Le; Eq; Neq] [bool_t; int_t; float_t] bool_t @
gen_rel  [And; Or]                 [bool_t; int_t; float_t] bool_t @
gen_rel  [Mod]                     [bool_t; int_t         ]  int_t @
gen_sign [Sub] int_t                                               @
[(Not, TUnit), bool_t]
|> prep_op_list

let  float_ops =
gen_ops float_t [Add; Sub; Mul; Div] [bool_t; int_t; float_t]        @
gen_rel    [Gt; Lt; Ge; Le; Eq; Neq] [bool_t; int_t; float_t] bool_t @
gen_rel    [And; Or]                 [bool_t; int_t; float_t] bool_t @
gen_sign   [Sub] float_t                                             @
[(Not, TUnit), bool_t]
|> prep_op_list

let   bool_ops =
gen_ops bool_t [Add; Sub; Mul; Div] [bool_t; int_t; float_t]        @
gen_rel   [Gt; Lt; Ge; Le; Eq; Neq] [bool_t; int_t; float_t] bool_t @
gen_rel   [Mod]                     [bool_t; int_t         ]  int_t @
gen_rel   [And; Or]                 [bool_t; int_t; float_t] bool_t @
gen_sign  [Sub]                                              bool_t @
[(Not, TUnit), bool_t]
|> prep_op_list

let string_ops = []
|> prep_op_list 

let ptr_ops =
gen_rel [Gt; Lt; Ge; Le; Eq; Neq] [ptr_t (t_of_param ptr_param_t)] bool_t @
[
  (Mul, TUnit), t_of_param ptr_param_t;
  ((Add, int_t), ptr_t (t_of_param ptr_param_t));
  ((Sub, int_t), ptr_t (t_of_param ptr_param_t));
  ((Sub, ptr_t (t_of_param ptr_param_t)), int_t);
]
|> prep_op_list

let   void_index = [] |> prep_access_list
let    int_index = [] |> prep_access_list
let  float_index = [] |> prep_access_list
let   bool_index = [] |> prep_access_list
let string_index = [] |> prep_access_list
let    ptr_index = [([int_t], t_of_param ptr_param_t)]
|> prep_access_list


let   void_call = [] |> prep_access_list
let    int_call = [] |> prep_access_list
let  float_call = [] |> prep_access_list
let   bool_call = [] |> prep_access_list
let string_call = [] |> prep_access_list
let    ptr_call = [] |> prep_access_list


let   void_attrs = { (Symbols.attrs_default()) with native =   void_native }
let    int_attrs = { (Symbols.attrs_default()) with native =    int_native }
let  float_attrs = { (Symbols.attrs_default()) with native =  float_native }
let   bool_attrs = { (Symbols.attrs_default()) with native =   bool_native }
let string_attrs = { (Symbols.attrs_default()) with native = string_native }
let    ptr_attrs = { (Symbols.attrs_default()) with native =    ptr_native }


let   void_info = Symbols.make_type   void_id   void_name   void_native TKClass   void_params   void_from   void_to   void_ops   void_index   void_call   void_attrs
let    int_info = Symbols.make_type    int_id    int_name    int_native TKClass    int_params    int_from    int_to    int_ops    int_index    int_call    int_attrs
let  float_info = Symbols.make_type  float_id  float_name  float_native TKClass  float_params  float_from  float_to  float_ops  float_index  float_call  float_attrs
let   bool_info = Symbols.make_type   bool_id   bool_name   bool_native TKClass   bool_params   bool_from   bool_to   bool_ops   bool_index   bool_call   bool_attrs
let string_info = Symbols.make_type string_id string_name string_native TKClass string_params string_from string_to string_ops string_index string_call string_attrs
let    ptr_info = Symbols.make_type    ptr_id    ptr_name    ptr_native TKClass    ptr_params    ptr_from    ptr_to    ptr_ops    ptr_index    ptr_call    ptr_attrs

let std_params = [
  ptr_param_t;
]

let std_types = [
    void_info;
     int_info;
   float_info;
    bool_info;
  string_info;
     ptr_info;
]