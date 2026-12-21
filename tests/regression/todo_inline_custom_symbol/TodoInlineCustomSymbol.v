(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(* WIP: direct inlined function symbols should not need spurious eta wrapping. *)

From Stdlib Require Import Nat.

Module TodoInlineCustomSymbol.

Parameter foreign_inc : nat -> nat.

Definition alias : nat -> nat :=
  foreign_inc.

Definition twice (n : nat) : nat :=
  alias (alias n).

Definition test_value : nat :=
  twice 3.

End TodoInlineCustomSymbol.

Require Crane.Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.

From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
From Stdlib Require List.
Import PrimString.PStringNotations List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.
#[global] Instance foreign_inc_mapping : OperationMapping (Ref TodoInlineCustomSymbol.foreign_inc) :=
  pure ["todo_inline_custom_symbol_support.h"] ["n"] (Call "inline_inc_impl" [] [Arg "n"]).
Crane Extraction "todo_inline_custom_symbol" TodoInlineCustomSymbol.
