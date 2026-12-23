(** Crane bug: compile error, "expected expression".  [ITree.cat],
    [ITree.subst] and [ITree.forever] are called by no name:
      return <crane::obj, uint64_t, uint64_t, uint64_t>(..);
    [ITree.bind], [ITree.iter], [ITree.map] and [ITree.ignore] are
    extracted.
    Found by cranefuzz round 59 (hand probe).
    Expected: compiles; [t] prints "a" and answers 8, [t_subst]
    prints "a" and answers 2.  [spin] never ends, and is not run. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree Recursion.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ItreeCombinatorsWithoutName.
Definition t : itree ioE nat :=
  ITree.cat (fun n => print "a" ;; Ret (n + 1)) (fun n => Ret (n * 2)) 3.

Definition t_subst : itree ioE nat :=
  ITree.subst (fun n => Ret (n + 1)) (print "a" ;; Ret 1).

Definition spin : itree ioE unit := ITree.forever (print "a").
End ItreeCombinatorsWithoutName.

Crane Extraction "itree_combinators_without_name" ItreeCombinatorsWithoutName.
