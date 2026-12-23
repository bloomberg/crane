(** A list of functions [A -> itree ioE A] is passed to a polymorphic function
    at [A := nat -> itree ioE unit].  The functions of the list and the
    parameter's elements answer one type.  Next to
    tests/regression/itree_ret_answers_function_in_list and
    unit_action_container_polymorphic_call.
    Found by cranefuzz round 59 (FZ_EFFX).
    Expected: [t] prints "aa" and answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module FunctionAnsweringUnitActionInList.
Definition chain {A : Type} (l : list (A -> itree ioE A)) (x : A)
  : itree ioE A :=
  fold_left (fun m f => y <- m ;; f y) l (Ret x).

Definition t : itree ioE nat :=
  g <- chain [fun _ : nat -> itree ioE unit => Ret (fun _ => print "a")]
             (fun _ => Ret tt) ;;
  g 1 ;; g 2 ;; Ret 1.
End FunctionAnsweringUnitActionInList.

Crane Extraction "function_answering_unit_action_in_list" FunctionAnsweringUnitActionInList.
