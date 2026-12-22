(** Crane bug: wrong effects.  An action stored in a constructor (of a list, an
    option, a pair, a record) is performed when the value is built, and using it
    performs nothing: [Some (print "x")] stores the [std::monostate] of
      []() { std::cout << "x"; return std::monostate{}; }()
    So [of_option] prints "x" and not "xx", [of_pair] "xy" and not "yxx", and
    [of_list] "xy" and not "xyxy".  tests/regression/effect_poly has a list of
    actions, but performs each once and in order, which comes out the
    same.
    Found by cranefuzz round 57 (hand probe after FZ_EFF).
    Expected: as above, and [of_record] "zxx". *)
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
