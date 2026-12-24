(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A local fixpoint answers an action answering an action answering a [nat],
    [itree ioE (itree ioE (itree ioE nat))]: its body returns at its own
    codomain, though the event type that names is written nowhere in C++.
    Under [CRANE_CHECK_IR] this failed, the body taken to return the
    enclosing function's [nat].  Found by cranefuzz (FZ_EFFX).
    [t] answers 2. *)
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
