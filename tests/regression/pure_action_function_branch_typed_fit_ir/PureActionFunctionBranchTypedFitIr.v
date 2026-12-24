(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** [Ret] answers a function answering an action, from an [if] of a lambda and
    a polymorphic call: the [if] answers a function, not the [unit] of the
    action that function answers.  Under [CRANE_CHECK_IR] this failed, a
    closure put in a slot of [unit].  Found by cranefuzz (FZ_EFFX).
    [t true] answers 4. *)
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
