type ctx = {
  symbols:         Symbols.t;
  mutable file:       File.t;
  mutable ret:  Ast.t option;
  mutable decl:  Id.t option;
  mutable errors: Err.t list;
}
val typecheck: Ast.modul -> Symbols.t -> Ast.tmodule * ctx