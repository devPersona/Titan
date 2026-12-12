open Ast

type symbol_attrs = {
  extern:   bool;
  native: string;
  getter:   Id.t;
}

type var_info = {
  id:            Id.t;
  name:        string;
  output: 	   string;
  loc:          Loc.t;
  kind:      var_kind;
  mutable      typ: t;
  attrs: symbol_attrs;
}
and var_kind =
| VKVar
| VKParam
| VKGlobalVar
| VKGlobalFunc


type type_info = {
  id:                         Id.t;
  name:                     string;
  output:	                 string;
  kind:                  type_kind;
  params:          type_param list;
  from:        (t, impl) Hashtbl.t;
  to_:         (t, impl) Hashtbl.t;
  ops:   (op * t, entry) Hashtbl.t;
  index: (t list, entry) Hashtbl.t;
  call:  (t list, entry) Hashtbl.t;
  attrs:              symbol_attrs;
}
and type_kind =
| TKParam
| TKClass
and type_param =
| TPTypename of Id.t
and entry = { impl: impl; res: t }
and impl =
| ImplBuiltin
| ImplMethod of Id.t

type t = {
  vars:  (Id.t, var_info ) Hashtbl.t;
  types: (Id.t, type_info) Hashtbl.t;
}



let make_var  id name output loc kind typ                            attrs = { id; name; output; loc; kind; typ;                                 attrs }
let make_type id name output     kind params from to_ ops index call attrs = { id; name; output;      kind; params; from; to_; ops; index; call; attrs }
let make_attrs extern native getter                                        = { extern; native; getter                                                  }

let attrs_default() = make_attrs false "" Id.none