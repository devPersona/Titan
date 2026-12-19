type env
type ctx = {
  symbols:                  Symbols.t;
  mutable local: (string * Id.t) list;
  mutable env:                    env;
  mutable file:                File.t;
  mutable errors:          Err.t list;
}
val resolve: Ast.modul -> Ast.modul * ctx