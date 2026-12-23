(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A class's method answering [unit] is called in a branch of a match whose
    value is used: the method returns [void], and the branch performs it and
    answers [std::monostate{}], as a call of a definition does.
    Found by cranefuzz (FZ_EFFX, Loopify everywhere).
    Expected: [t true] prints "a", [t false] prints "bbb"; both answer 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module UnitMethodCallInBranch.

Class logger : Type := { log : string -> itree ioE unit }.
Definition l_out : logger := {| log := fun s => print s |}.

Definition when (c : bool) (m : itree ioE unit) : itree ioE unit := if c then m else Ret tt.
Fixpoint rep (n : nat) (m : itree ioE unit) : itree ioE unit :=
  match n with O => Ret tt | S k => m ;; rep k m end.

Definition t (c : bool) : itree ioE nat :=
  when true (if c then @log l_out "a" else rep 3 (print "b")) ;; Ret 1.

End UnitMethodCallInBranch.

Crane Extraction "unit_method_call_in_branch" UnitMethodCallInBranch.
