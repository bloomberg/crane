(** In a function argument that answers [itree E unit], one branch is [Ret] of
    a [unit] that is itself computed by an [if].  Its value is [tt], whichever
    branch computes it.
    Expected: both definitions print nothing. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module RetComputedUnitInClosure.
Fixpoint each (f : nat -> itree ioE unit) (l : list nat) : itree ioE unit :=
  match l with [] => Ret tt | x :: r => f x ;; each f r end.

Definition in_each : itree ioE nat :=
  each (fun n => if Nat.even n then Ret tt
                 else Ret (if Nat.ltb n 2 then tt else tt)) [1; 2] ;; Ret 1.

Definition in_iter : itree ioE nat :=
  ITree.iter (fun k : nat =>
    match k with
    | O => Ret (inr tt)
    | S k => (if Nat.even k then Ret tt
              else Ret (if Nat.ltb k 2 then tt else tt)) ;; Ret (inl k)
    end) 2 ;; Ret 2.
End RetComputedUnitInClosure.

Crane Extraction "ret_computed_unit_in_closure" RetComputedUnitInClosure.
