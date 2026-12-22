(** Crane bug: under [CRANE_CHECK_IR=1] extraction stops in the typed fit
    check: a closure put in a slot of a function type (destination, unrelated).
    In a local function called twice, an action is chosen by a polymorphic
    [pick], stored in a record and projected out again.  Without the record, or
    without the local function, the check accepts.  The C++ is right with the
    check off.
    Found by cranefuzz round 58 (FZ_EFFX).
    Expected: extracts; [t] prints "aa" and answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module RecordActionChoiceInClosureIr.
Record job : Type := mkjob { act : itree ioE unit; other : nat }.

Definition pick {A : Type} (c : bool) (x y : A) : A := if c then x else y.

Definition t : itree ioE nat :=
  let f : nat -> itree ioE unit :=
    fun x => act (mkjob (pick true (print "a") (Ret tt)) 2) in
  f 2 ;; f 3 ;; Ret 1.
End RecordActionChoiceInClosureIr.

Crane Extraction "record_action_choice_in_closure_ir" RecordActionChoiceInClosureIr.
