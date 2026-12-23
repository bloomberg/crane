(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** What answers [unit] is run as statements where it stands.  Two in a row
    declare variables of one name, by a [bind], by taking a pair apart, or by
    a [let]: each is a block of its own.
    Found by cranefuzz (FZ_ST, FZ_ARRAYS).
    Expected: [two 1 2] prints "bd" and answers 1, [three (1, 0) (1, 1)]
    prints "ad" and answers 1, [four 1 2] is 3. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From ITree Require Import ITree.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module UnitActionsDeclaringOneName.

Definition two (a b : nat) : itree ioE nat :=
  (x <- Ret (a + 1) ;; y <- Ret (x * x + x) ;; if Nat.eqb y (x + b) then print "a" else print "b") ;;
  (x <- Ret (b + 1) ;; y <- Ret (x * x + x) ;; if Nat.eqb y (x + a) then print "c" else print "d") ;;
  Ret 1.

Definition three (p : nat * nat) (q : nat * nat) : itree ioE nat :=
  (let (x, y) := p in if Nat.eqb x (y + x) then print "a" else print "b") ;;
  (let (x, y) := q in if Nat.eqb x (y + x) then print "c" else print "d") ;;
  Ret 1.

Definition four (a b : nat) : nat :=
  let u := (let z := a * a in if Nat.eqb z (z + b) then tt else tt) in
  let w := (let z := b * b in if Nat.eqb z (z + a) then tt else tt) in
  match u, w with tt, tt => 3 end.

End UnitActionsDeclaringOneName.

Crane Extraction "unit_actions_declaring_one_name" UnitActionsDeclaringOneName.
