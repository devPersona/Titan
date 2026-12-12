open Err
open Ast
open Parse.Parser
open Semantics.Resolver
open Semantics.Typechecker
open Cpp.Lowerer
open Cpp.Gen

let () =
  let file = File.make "input.ttn" in
  try
    let m = parse file in
    let m, rctx = resolve m in
    if rctx.errors <> [] then rctx.errors |> List.rev |> Err.fail_list else
    let checked, tctx = typecheck m rctx.symbols in
    if tctx.errors <> [] then tctx.errors |> List.rev |> Err.fail_list else
    lower checked tctx.symbols |> emit;
    Filename.quote_command "g++" ["out.cpp"; "-o"; "out"; "-std=c++20"] |> Sys.command |> exit
  with Err.Error k -> Err.handle k