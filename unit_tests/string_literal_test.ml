(* C++ string literal escaping ({!Cpp_ir.String_literal}). *)

open Crane_plugin

let check name cond =
  if not cond then (
    Printf.eprintf "string_literal: %s\n" name;
    exit 1 )

let escape = Cpp_ir.String_literal.escape

let () =
  check "printable ASCII is itself" (escape "abc XYZ 019 ~" = "abc XYZ 019 ~");
  check "quote and backslash" (escape "\"\\" = "\\\"\\\\");
  check "named control characters" (escape "\n\r\t" = "\\n\\r\\t");
  check "other bytes are three octal digits" (escape "\x01\x7f\xc3\xa9" = "\\001\\177\\303\\251");
  check "an octal escape is not extended by a digit" (escape "\x019" = "\\0019");
  check "no trigraph" (escape "??=" = "?\\?=");
  check "quoted" (Cpp_ir.String_literal.quote "a\"" = "\"a\\\"\"")
