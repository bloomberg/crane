(** An action's answer has a type computed by a match, [ty b].  Bound at
    [ty true], the answer is a [nat], and the box it comes in is opened there.
    Found by cranefuzz round 59 (hand probe).
    Expected: [t] prints nothing and answers 5. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ActionAnsweringTypeFamilyBound.
Definition ty (b : bool) : Type := if b then nat else bool.

Definition ask (b : bool) : itree ioE (ty b) :=
  match b return itree ioE (ty b) with true => Ret 4 | false => Ret true end.

Definition t : itree ioE nat := x <- ask true ;; Ret (x + 1).
End ActionAnsweringTypeFamilyBound.

Crane Extraction "action_answering_type_family_bound" ActionAnsweringTypeFamilyBound.
