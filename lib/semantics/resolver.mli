type env
type ctx = {
  symbols:                 Symbols.t;
  local: (string,    Id.t) Hashtbl.t;
  mutable env:          		 env;
  mutable file:               File.t;
  mutable errors:         Err.t list;
}
val resolve: Ast.modul -> Ast.modul * ctx