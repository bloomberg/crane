(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** C++ string literals: the one escaper every writer of one uses. *)

(** Escape a byte string for emission inside a double-quoted C++ string literal.

    A primitive Rocq [String] can contain any byte, including quotes,
    backslashes, newlines, and comment delimiters. Emitting those verbatim would
    terminate the literal early or otherwise corrupt (or inject into) the
    generated C++ source (CWE-116/CWE-94). We therefore escape the C++-
    significant characters and render every other non-printable byte as a
    three-digit octal escape ([\\ooo]) — octal is bounded to three digits, so
    unlike [\\x…] it cannot swallow a following hex digit. Note this differs from
    OCaml's [String.escaped], whose [\\ddd] escapes are decimal and would be
    misread by C++ as octal. A [?] after a [?] is escaped as [\\?]: an
    unescaped [??=] is a trigraph, which C++17 ignores but clang warns about
    ([-Wtrigraphs]). *)
let escape (s : string) : string =
  let buf = Buffer.create (String.length s + 2) in
  String.iteri
    (fun i c ->
      match c with
      | '?' when i > 0 && s.[i - 1] = '?' -> Buffer.add_string buf "\\?"
      | '"' -> Buffer.add_string buf "\\\""
      | '\\' -> Buffer.add_string buf "\\\\"
      | '\n' -> Buffer.add_string buf "\\n"
      | '\r' -> Buffer.add_string buf "\\r"
      | '\t' -> Buffer.add_string buf "\\t"
      | c when Char.code c >= 0x20 && Char.code c < 0x7f -> Buffer.add_char buf c
      | c -> Buffer.add_string buf (Printf.sprintf "\\%03o" (Char.code c)) )
    s;
  Buffer.contents buf

(** [s] as a C++ string literal: escaped ({!escape}) and quoted. *)
let quote (s : string) : string = "\"" ^ escape s ^ "\""
