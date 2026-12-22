(** Crane bug: compile error, "expected expression".  [ITree.ignore] is written
    with its template arguments and without its name:
      <void, uint64_t>([]() { .. }());
    Found by cranefuzz round 57 (hand probe in round 57).
    Expected: compiles; [t] prints "x" and answers 2. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ItreeIgnore.
Definition t : itree ioE nat := ITree.ignore (print "x" ;; Ret 1) ;; Ret 2.
End ItreeIgnore.

Crane Extraction "itree_ignore" ItreeIgnore.
