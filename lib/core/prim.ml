open Ast
open Symbols

let t_of_param p          = TID (p.id, [])
let prep_conv_list   list = list |> List.map (fun t        -> t,          ImplBuiltin       ) 
let   prep_op_list   list = list |> List.map (fun (l, res) -> l, { impl = ImplBuiltin; res })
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
let ptr_wrap t = TID (ptr_id, [ptr_param_t.id, t])

let   void_params = []
let    int_params = []
let  float_params = []
let   bool_params = []
let string_params = []
let    ptr_params = [GPTypename ptr_param_t.id]

let   void_view = PVID   void_id
let    int_view = PVID    int_id
let  float_view = PVID  float_id
let   bool_view = PVID   bool_id
let string_view = PVID string_id
let    ptr_view = PVGeneric (ptr_id, [PVParam])

let   void_t = TID (  void_id, [])
let    int_t = TID (   int_id, [])
let  float_t = TID ( float_id, [])
let   bool_t = TID (  bool_id, [])
let string_t = TID (string_id, [])
let    ptr_t = ptr_wrap (t_of_param ptr_param_t)


let  void_to    = prep_conv_list []
let  void_from  = prep_conv_list []

let  int_to     = prep_conv_list [ PVID float_id; ]
let  int_from   = prep_conv_list []

let  float_to   = prep_conv_list []
let  float_from = prep_conv_list []

let   bool_to   = prep_conv_list [ PVID int_id; PVID float_id ]
let   bool_from = prep_conv_list [ PVID int_id; PVID float_id ]

let string_to   = prep_conv_list []
let string_from = prep_conv_list []

let    ptr_to   = prep_conv_list [ PVGeneric (ptr_id, [ PVID void_id ]) ]
let    ptr_from = prep_conv_list [ PVGeneric (ptr_id, [ PVID void_id ]) ]



let rank v =
	match v with
	| v when v =  bool_view -> 1
	| v when v =   int_view -> 2
	| v when v = float_view -> 3
	| _ -> 0

let of_view v =
	match v with
	| v when v =  bool_view ->  bool_t 
	| v when v =   int_view ->   int_t 
	| v when v = float_view -> float_t 
	| _ -> assert false

let promote v1 v2 =
	if rank v1 > rank v2 then of_view v1 else of_view v2

let gen_simple ops rights res =
	List.map (fun o ->
		List.map (fun r -> (o, r), res) rights
	) ops |> List.flatten
let comp_ops = gen_simple [Eq; Neq; Gt; Ge; Lt; Le] [bool_view; int_view; float_view] bool_t 

let gen_promote left ops rights =
	List.map (fun o ->
		List.map (fun r -> (o, r), promote left r) rights
	) ops |> List.flatten
let promote_ops t = gen_promote t [Add; Sub; Mul; Div] [bool_view; int_view; float_view]
let not_op = [((Not, PVNone),  bool_t)]

let   void_ops = [

] |> prep_op_list

let    int_ops = 
promote_ops int_view @
comp_ops @
not_op
|> prep_op_list

let  float_ops = 
promote_ops float_view @
comp_ops 			   @
not_op
|> prep_op_list

let   bool_ops = 
promote_ops bool_view @
comp_ops 			  @
not_op
|> prep_op_list

let string_ops = [

] |> prep_op_list

let ptr_ops = [
	((Add, int_view), ptr_t);
	((Sub, ptr_view), int_t);
  ((Mul,   PVNone), t_of_param ptr_param_t);
] @ not_op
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







let sizeof_base_id = Id.var()
let sizeof_base_param_t = make_param "T"
let sizeof_base_attrs = make_attrs true false "sizeof" Id.none
let sizeof_base_info = Symbols.make_var sizeof_base_id "_sizeof" "" None VKGlobalFunc (TPoly ([GPTypename sizeof_base_param_t.id], TFunc (TUnit, int_t))) sizeof_base_attrs

let sizeof_id = Id.var()
let sizeof_attrs = make_attrs false false "" sizeof_base_id
let sizeof_info = Symbols.make_var sizeof_id "sizeof" "" None VKGlobalVar (TPoly ([GPTypename sizeof_base_param_t.id], int_t)) sizeof_attrs

let nullptr_id = Id.var()
let nullptr_attrs = make_attrs true false "nullptr" Id.none
let nullptr_info = Symbols.make_var nullptr_id "nullptr" "" None VKGlobalVar (ptr_wrap void_t) nullptr_attrs

let std_vars = [
  sizeof_base_info;
  sizeof_info;
  nullptr_info;
]

let local_vars = [
  sizeof_info;
  nullptr_info;
] |> List.map (fun (info:var_info) -> (info.name, info.id))

let std_params = [
  ptr_param_t;
  sizeof_base_param_t;
]

let std_types = [
    void_info;
     int_info;
   float_info;
    bool_info;
  string_info;
     ptr_info;
]


let local_types = std_types |> List.map (fun info -> (info.name, info.id))