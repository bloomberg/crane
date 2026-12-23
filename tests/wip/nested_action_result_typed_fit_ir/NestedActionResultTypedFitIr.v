(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug, under [CRANE_CHECK_IR] only: extraction of [t] fails with

      Crane IR check (typed fit): a value of type closure ()->fn()->uint64_t
      put in a slot of type nat (destination, unrelated)

    A local fixpoint answers an action answering an action answering a [nat],
    [itree ioE (itree ioE (itree ioE nat))].  One level less, the check
    accepts.  The C++ is right without the check.
    Found by cranefuzz (FZ_EFFX).
    Expected: extracts, and [t] answers 2. *)
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree.
Local Open Scope itree_scope.

Module NestedActionResultTypedFitIr.

Notation I := (itree ioE).

Definition t : I nat :=
  a <- ((fix go (n : nat) (x : nat) {struct n} : I (I (I nat)) :=
    match n with
    | O => Ret (Ret (Ret x : I nat) : I (I nat))
    | S i => go i (S x)
    end) 1 1) ;;
  b <- a ;;
  b.

End NestedActionResultTypedFitIr.

Crane Extraction "nested_action_result_typed_fit_ir" NestedActionResultTypedFitIr.
