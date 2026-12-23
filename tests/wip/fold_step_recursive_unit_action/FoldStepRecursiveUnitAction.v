(** Crane bug: compile error, "no matching function for call to 'foldM'".  A
    recursive action answers an action answering [unit], and the step of a
    polymorphic fold is a call to it.  The step answers a
    [crane::fn<void(..)>] where the fold, at [crane::fn<std::monostate(..)>],
    requires that.  A step that builds its answer, [Ret (m ;; ..)],
    compiles.
    Found by cranefuzz round 59 (FZ_EFFX).
    Expected: compiles; [t] prints "z" and answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree Recursion.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module FoldStepRecursiveUnitAction.
Fixpoint foldM {A B : Type} (f : B -> A -> itree ioE B) (l : list A) (z : B)
  : itree ioE B :=
  match l with [] => Ret z | x :: r => y <- f z x ;; foldM f r y end.

Fixpoint p (n : nat) (l : list nat) : itree ioE (itree ioE unit) :=
  match n with
  | O => Ret (print "z")
  | S k => foldM (fun _ _ => p k []) (map S l) (Ret tt)
  end.

Definition t : itree ioE nat := m <- p 1 [1] ;; m ;; Ret 1.
End FoldStepRecursiveUnitAction.

Crane Extraction "fold_step_recursive_unit_action" FoldStepRecursiveUnitAction.
