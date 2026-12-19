open Ast

type symbol_attrs = {
  extern:   bool;
  rec_:     bool;
  native: string;
  getter:   Id.t;
}

type var_info = {
  id:            Id.t;
  name:        string;
  output: 	   string;
  loc:   Loc.t option;
  kind:      var_kind;
  mutable      typ: t;
  attrs: symbol_attrs;
}
and var_kind =
| VKVar
| VKParam
| VKGlobalVar
| VKGlobalFunc


and type_info = {
  id:                               Id.t;
  name:                           string;
  output:                         string;
  kind:                        type_kind;
  params:             generic_param list;
  from: (      param_view  *  impl) list;
  to_:  (      param_view  *  impl) list;
  ops:  ((op * param_view) * entry) list;
  index:       (t list, entry) Hashtbl.t;
  call:        (t list, entry) Hashtbl.t;
  attrs:                    symbol_attrs;
}
and type_kind =
| TKParam
| TKClass
and entry = { impl: impl; res: t }
and impl =
| ImplBuiltin
| ImplMethod of Id.t
and param_view =
| PVNone
| PVParam
| PVID      of Id.t
| PVGeneric of Id.t * param_view list
| PVTuple   of param_view list
| PVFunc    of param_view * param_view

type t = {
  vars:  (Id.t, var_info ) Hashtbl.t;
  types: (Id.t, type_info) Hashtbl.t;
}


type type_view =
| TVNone
| TVID      of Id.t
| TVGeneric of Id.t * type_view list
| TVTuple   of type_view list
| TVFunc    of type_view * type_view


let rec view_of_type t =
  match t with
  | TUnit          -> TVNone
  | TID (id, [])   -> TVID id
  | TID (id, args) -> TVGeneric (id, List.map (fun (_, t) -> view_of_type t) args)
  | TTuple types   -> TVTuple (List.map view_of_type types)
  | TFunc (p, r)   -> TVFunc  (view_of_type p, view_of_type r)
  | TPoly (_, t)   -> view_of_type t
  | _              -> assert false
let rec view_score p_view t_view =
  match p_view, t_view with
  | PVNone, TVNone
  | PVParam, _                                -> 1
  | PVID    id1, TVID      id2 when id1 = id2 -> 2
  | PVTuple vs1, TVTuple   vs2 when List.compare_lengths vs1 vs2 = 0 ->
    let vs = List.map2 view_score vs1 vs2 in if List.mem (-1) vs then -1 else List.fold_left (fun acc i -> acc + i) 2 vs
  | PVFunc (pv1, rv1), TVFunc (pv2, rv2)                                 ->
    let pv = view_score pv1 pv2 in if pv = -1 then -1 else
    let rv = view_score rv1 rv2 in if rv = -1 then -1 else
    pv + rv + 2
  | PVGeneric (id1, as1), TVGeneric (id2, as2) when id1 = id2 && List.compare_lengths as1 as2 = 0 ->
    let args = List.map2 view_score as1 as2 in if List.mem (-1) args then -1 else List.fold_left (fun acc i -> acc + i) 2 args
  | _ -> -1
let best_match entries t =
  let t_view = view_of_type t in
  let scores = List.map (fun (v, t) -> (view_score v t_view, t)) entries |> List.filter (fun (s, _) -> s <> -1) in if scores = [] then None else
  let max = List.fold_left (fun max (s, _) -> if s > max then s else max) 0 scores in
  Some (List.filter_map (fun (s, t) -> if s = max then Some t else None) scores)


let rec best_op_match entries op t =
  let t_view = view_of_type t in
  let entries = List.filter (fun ((o, _), _) -> o = op) entries in
  let scores = List.map (fun ((_, v), t) -> (view_score v t_view, t)) entries |> List.filter (fun (s, _) -> s <> -1) in if scores = [] then None else
  let max = List.fold_left (fun max (s, _) -> if s > max then s else max) 0 scores in
  Some (List.filter_map (fun (s, t) -> if s = max then Some t else None) scores)

let make_var  id name output loc kind typ                            attrs = { id; name; output; loc; kind; typ;                                 attrs }
let make_type id name output     kind params from to_ ops index call attrs = { id; name; output;      kind; params; from; to_; ops; index; call; attrs }
let make_attrs extern rec_ native getter                                   = { extern; rec_; native; getter                                            }
let attrs_default()                                                        = make_attrs false false "" Id.none
let make_param   name                                                      = make_type (Id.typ()) name name TKParam [] [] [] [] (Hashtbl.create 0) (Hashtbl.create 0) (attrs_default()) 
