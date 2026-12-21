(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A block template ([%result]) whose text holds a [for] header with an
    empty clause, used as a value.  The printer writes a block's statements
    one per line by splitting it at the semicolons that end them, and used to
    split inside the header too, dropping the empty condition of
    [for (init;; step)].  As a value the block is an immediately invoked
    lambda, which has to capture the locals its arguments read -- and only
    then: a lambda at namespace scope may not have a capture default. *)

From Crane Require Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
From Stdlib Require List.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
Import Crane.Mapping.Descriptor Crane.Mapping.Cpp.
Import PrimString.PStringNotations.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

Axiom first_at_least : nat -> nat.
#[global] Instance first_at_least_mapping : OperationMapping (Ref (@first_at_least)) :=
  pure_cpp [] ["x0"]
    (WithBody "" "for (unsigned int _i = 0;; ++_i) { if (_i >= %arg(x0)) { %result = _i; break; } }").

Module BlockTemplateForHeader.

Definition next_after (n : nat) : nat := first_at_least n + 1.

Definition past_ten : nat := first_at_least 10.

End BlockTemplateForHeader.

Crane Extraction "block_template_for_header" BlockTemplateForHeader.
