(** An action stored in a constructor -- of a list, an option, a pair, a
    record -- is held suspended there: building the value performs nothing,
    and each use of the action performs it.
    Expected: [of_option] prints "xx", [of_pair] "yxx", [of_list] "xyxy" and
    [of_record] "zxx". *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module StoredActionPerformedWhenBuilt.
Definition of_option : itree ioE nat :=
  let o := Some (print "x" : itree ioE unit) in
  match o with Some m => m ;; m | None => Ret tt end ;; Ret 1.

Definition of_pair : itree ioE nat :=
  let q := (print "x" : itree ioE unit, print "y" : itree ioE unit) in
  snd q ;; fst q ;; fst q ;; Ret 2.

Fixpoint perform (l : list (itree ioE unit)) : itree ioE unit :=
  match l with [] => Ret tt | m :: r => m ;; perform r end.
Definition of_list : itree ioE nat :=
  let l := [print "x"; print "y"] in perform l ;; perform l ;; Ret 3.

Record job : Type := Job { run_it : itree ioE unit; size : nat }.
Definition of_record : itree ioE nat :=
  let j := Job (print "x") 4 in
  print "z" ;; run_it j ;; run_it j ;; Ret (size j).
End StoredActionPerformedWhenBuilt.

Crane Extraction "stored_action_performed_when_built" StoredActionPerformedWhenBuilt.
