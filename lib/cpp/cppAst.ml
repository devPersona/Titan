open Ast

type t =
| CppTAuto
| CppTDeclT   of expr
| CppTDeclTAuto
| CppTRef     of t
| CppTPtr     of t
| CppTName    of string
| CppTGeneric of string * t list
| CppTTuple   of t list
| CppTFunc    of (t list) * t
| CppTUnit

and param = { name: string; typ: t }

and stmt =
| CppSExpr   of expr
| CppSReturn of expr
| CppSDecl   of decl_info
| CppSBlock  of stmt list
| CppSIf     of expr * stmt * stmt

and expr =
| CppEEmpty
| CppELit      of lit
| CppEVar      of string
| CppEBinOp    of expr * op * expr
| CppELUnOp    of op * expr
| CppETuple    of expr list * t
| CppECall     of expr * expr list
| CppEIndex    of expr * expr list
| CppELambda   of lambda_info
| CppEBlock    of stmt list
| CppETri      of expr * expr * expr
| CppECast     of t * expr
| CppESCast    of t * expr
| CppERCast    of t * expr
| CppEReturn   of expr * t
| CppETupleAcc of expr * int

and lambda_info = { ret: t; params: param list; body: stmt list } 
and decl_info   = { name: string; typ: t; value: expr }

type item =
| CppIVar  of decl_info
| CppIFunc of func_info
and func_info = { name: string; ret: t; params: param list; body: stmt list }

type header = { path: string; std: bool }
type modul = { name: string; items: item list; headers: header list; main: item option }