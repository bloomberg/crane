(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A condition a mapping writes with an operator, [a < b], is negated in
    parentheses, [!(a < b)]: the branch of the [if] that does nothing is not
    written, and the other stands under the negated test.
    Found by cranefuzz (FZ_EFFX, FZ_GMP).
    Expected: [t 0 3] prints "ne", [t 3 3] prints "ge", [t 7 9] prints "nex";
    each answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.NatGMP Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree.
From Stdlib Require Import PeanoNat.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module NegatedConditionGmp.

Definition t (a b : nat) : itree ioE nat :=
  (if Nat.ltb a b then Ret tt else print "ge") ;;
  (if Nat.eqb a b then Ret tt else print "ne") ;;
  (if andb (Nat.leb a b) (Nat.leb b 5) then Ret tt else print "x") ;;
  Ret 1.

End NegatedConditionGmp.

Crane Extraction "negated_condition_gmp" NegatedConditionGmp.
