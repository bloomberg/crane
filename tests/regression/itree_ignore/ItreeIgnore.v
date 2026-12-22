(** [ITree.ignore] in an erased [itree] performs its action and drops the
    answer.
    Expected: [t] prints "x" and answers 2. *)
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
