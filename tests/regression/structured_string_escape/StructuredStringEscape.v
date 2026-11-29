(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A structured operation body's string literal holding bytes outside
    printable ASCII, used with a string literal argument and with a computed
    one.  The string literal argument sent the call down the text path,
    whose text escaped the body's literal with OCaml's [String.escaped]:
    decimal escapes, which C++ reads as octal, so ["é"] became six wrong
    bytes. *)

From Crane Require Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
From Stdlib Require List.
Require Import PrimString.

Axiom mark : string -> string.

Module StructuredStringEscape.

Definition marked_literal : string := mark "x".

Definition marked (s : string) : string := mark (cat s s).

End StructuredStringEscape.

Require Crane.Extraction.
Import Crane.Mapping.Descriptor Crane.Mapping.Cpp List.ListNotations Crane.Cpp.
Import PrimString.PStringNotations.
Local Open Scope pstring_scope.

#[global] Instance mark_mapping : OperationMapping (Ref (@mark)) :=
  pure_cpp [] ["s"] (Structured (Binop (Add Unchecked) (StringLit "é") (Arg "s"))).

Require Import Crane.Mapping.Std.
Crane Extraction "structured_string_escape" StructuredStringEscape.
