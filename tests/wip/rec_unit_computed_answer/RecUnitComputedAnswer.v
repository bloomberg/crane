(** Crane bug: compile error, "return type 'void' must match previous return
    type 'std::monostate' when lambda expression has unspecified explicit
    return type".  In a [rec] answering [unit] one branch is [Ret tt], and
    another answers a computed [unit]:
      return [&]() -> void { .. }();
    A definition with the same match compiles.
    Found by cranefuzz round 59 (FZ_EFFX).
    Expected: compiles; [t] prints nothing and answers 3. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree Recursion.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module RecUnitComputedAnswer.
Definition f (x : bool) (n : nat) : itree ioE unit :=
  rec (fun k : nat =>
    match k with
    | O => Ret tt
    | S _ => Ret (if x then tt else tt)
    end) n.

Definition t : itree ioE nat := f true 0 ;; f false 1 ;; Ret 3.
End RecUnitComputedAnswer.

Crane Extraction "rec_unit_computed_answer" RecUnitComputedAnswer.
