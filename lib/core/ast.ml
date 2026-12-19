type pos = int



type lit = 
| LInt    of int
| LFloat  of float
| LBool   of bool
| LString of string

type op =
| Asg   (* =  *)
| Add   (* +  *)
| Sub   (* -  *)
| Mul   (* *  *)
| Div   (* /  *)
| Mod   (* %  *)
| Not   (* !  *)
| Eq    (* == *)
| Neq   (* != *)
| Gt    (* >  *)
| Lt    (* <  *)
| Ge    (* >= *)
| Le    (* <= *)
| BAnd  (* &  *)
| And   (* && *)
| BOr   (* |  *)
| Or    (* || *)

type kw =
| Var    (* var      *)
| Func   (* function *)
| Ret    (* return   *)
| True   (* true     *)
| False  (* false    *)
| If     (* if       *)
| Else   (* else     *)
| While  (* while    *)
| Extern (* extern   *)

type punc =
| LParen   (* (  *)
| RParen   (* )  *)
| LBracket (* [  *)
| RBracket (* ]  *)
| LBrace   (* {  *)
| RBrace   (* }  *)
| Comma    (* ,  *)
| Col      (* :  *)
| SemiCol  (* ;  *)
| RArrow   (* -> *)
| QMark    (* ?  *)
| At       (* @  *)
| AtCol    (* @: *)
| Pip      (* |  *)

type token_def =
| EOF
| Lit     of lit
| Op      of op
| Kw      of kw
| Punc    of punc
| Ident   of string
| Comment of string

type token = token_def * Span.t



type name = { name: string; span: Span.t }

type t =
| TName    of name
| TGeneric of name * t list
| TTuple   of t list
| TFunc    of t * t
| TPoly    of generic_param list * t
| TID      of Id.t * (Id.t * t) list
| TUnit
| TUnknown

and expr_def =
| EEmpty
| ELit     of lit
| EVar     of string
| EBinOp   of expr * op * expr
| ELUnOp   of op * expr
| ERUnOp   of expr * op
| EIf      of expr * expr * expr
| EWhile   of expr * expr
| ETuple   of expr list
| EArray   of expr list
| ECall    of expr * expr
| EGeneric of expr * (Id.t * t) list
| EIndex   of expr * expr list
| EDecl    of name * t * expr
| ELambda  of param list * t * expr
| EBlock   of stmt list
| EReturn  of expr
| EType    of t
| EID      of Id.t
| EDeclID  of Id.t * t * expr
and expr = { expr: expr_def; span: Span.t; attrs: attr list }

and stmt_def =
| SExpr of expr
and stmt = { stmt: stmt_def; span: Span.t }

and param_def =
| PName of name * t
| PID   of Id.t * t
and param = { param: param_def; span: Span.t }

and generic_param =
| GPName     of name
| GPTypename of Id.t

and attb_def =
| AttrExtern
| AttrRec
| AttrNative of string
| AttrGet    of Id.t
| AttrMeta   of name * meta_arg list
and attr = { attr: attb_def; span: Span.t }

and meta_arg_def =
| MAExpr of expr 
and meta_arg = { arg: meta_arg_def; span: Span.t }


type item_def = (* IType later *)
| IVar  of name * t * expr
| IFunc of name * param list * t * expr
type item = { item: item_def; span: Span.t; id: Id.t; attrs: attr list }

type modul = {
  file:      File.t;
  name: string list;
  items:  item list;
  entry:       bool;
  main:        Id.t;
}



type conv =
| ConvStatic of Id.t
| ConvMethod of Id.t
| ConvTuple  of conv list
| ConvBuiltin
| ConvNone

type texpr_def =
| TEEmpty
| TELit     of lit
| TEID      of Id.t
| TEBinOp   of texpr * op * texpr
| TELUnOp   of op * texpr
| TERUnOp   of texpr * op
| TEIf      of texpr * texpr * texpr
| TEWhile   of texpr * texpr
| TETuple   of texpr list
| TECall    of texpr * texpr
| TEGeneric of texpr * (Id.t * t) list
| TEIndex   of texpr * texpr list
| TEDeclID  of Id.t * t * texpr
| TELambda  of tparam list * t * texpr
| TEBlock   of tstmt list
| TEReturn  of texpr
| TEType    of t
| TEConv    of texpr * conv
and texpr = { texpr: texpr_def; typ: t; span: Span.t }

and tparam = { id: Id.t; typ: t; span: Span.t }

and tstmt_def = 
| TSExpr of texpr
and tstmt = { tstmt: tstmt_def; typ: t; span: Span.t }

type titem_def =
| TIVar  of Id.t               * t * texpr
| TIFunc of Id.t * tparam list * t * texpr
and titem = { titem: titem_def; span: Span.t }

type tmodule = {
  file:        File.t;
  name:   string list;
  items:   titem list;
  entry:         bool;
  main:          Id.t;
}
