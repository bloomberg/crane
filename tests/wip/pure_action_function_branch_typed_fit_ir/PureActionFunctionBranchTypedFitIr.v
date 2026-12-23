(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug, under [CRANE_CHECK_IR] only: extraction of [t] fails with

      Crane IR check (typed fit): a value of type closure (nat)->unit put in
      a slot of type unit (destination, unrelated)

    [Ret] answers a function answering an action, from an [if] of a lambda and
    a polymorphic call; nothing reads the answer.  The C++ is right without
    the check.
    Found by cranefuzz (FZ_EFFX).
    Expected: extracts, and [t true] answers 4. *)
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree.
Local Open Scope itree_scope.

Module PureActionFunctionBranchTypedFitIr.

Definition pick {A : Type} (c : bool) (x y : A) : A := if c then x else y.

Definition t (b : bool) : itree ioE nat :=
  r <- Ret (if b then (fun _ : nat => (Ret tt : itree ioE unit))
            else pick true
                   (fun _ : nat => (Ret tt : itree ioE unit))
                   (fun _ : nat => (Ret tt : itree ioE unit))) ;;
  Ret 4.

End PureActionFunctionBranchTypedFitIr.

Crane Extraction "pure_action_function_branch_typed_fit_ir" PureActionFunctionBranchTypedFitIr.
