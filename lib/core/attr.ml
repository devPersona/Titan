open Ast

type t = attr

let make attr span = { attr; span }

let name attr =
  match attr.attr with
  | AttrExtern      -> "extern"
  | AttrRec         -> "rec"
  | AttrNative   _  -> "native"
  | AttrGet      _  -> "get"
  | AttrMeta (n, _) -> n.name

let is_valid name =
  match name with
  | "rec"
  | "native"
  | "get"    -> true
  | _        -> false

let arg_count name =
  match name with
  | "rec"    -> 0
  | "native" -> 1
  | "get"    -> 1
  | _        -> assert false

let is_same attr1 attr2 =
  name attr1 = name attr2

let allowed_dupe attr =
  match attr.attr with
  | AttrMeta   _ -> assert false
  | _            -> false

let allowed_in_expr attr e =
  match attr.attr, e with
  | AttrRec     , EDecl _ -> true
  | AttrNative _, EDecl _ -> true
  | AttrGet    _, EDecl _ -> true
  | AttrMeta   _, _       -> assert false
  | _                     -> false

let allowed_in_item attr i =
  match attr.attr, i with
  | AttrExtern,   _ -> true
  | AttrRec     , _ -> true
  | AttrNative _, _ -> true
  | AttrGet    _, _ -> true
  | AttrMeta   _, _ -> assert false