type t = { file: File.t; span: Span.t }

let make file span = { file; span }
let line_col loc = (File.line_col loc.file loc.span.s, File.line_col loc.file loc.span.e)