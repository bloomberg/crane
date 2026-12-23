(** Crane bug: under [CRANE_CHECK_IR=1] extraction stops in the typed fit
    check: a closure put in a slot of a function type (destination,
    unrelated).  A local function's body is an [ITree.iter] answering
    [unit].  Answering a [bool], or in a definition instead of a [let], the
    check accepts.  The C++ is right with the check off.
    This was accepted at c1263ade3, before the fixes of the round 58
    tests.
    Found by cranefuzz round 59 (FZ_EFFX).
    Expected: extracts; [t] prints "qq" and answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree Recursion.
From Stdlib Require Import List.
Import ListNotations ITreeNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module LocalFunctionIterUnitIr.
Definition t : itree ioE nat :=
  let f : nat -> itree ioE unit := fun x =>
    ITree.iter (fun k : nat => match k with
                               | O => Ret (inr tt)
                               | S k => print "q" ;; Ret (inl k)
                               end) x in
  f 2 ;; Ret 1.
End LocalFunctionIterUnitIr.

Crane Extraction "local_function_iter_unit_ir" LocalFunctionIterUnitIr.
