(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Values that take statements to compute, at each place one can stand: a
    [let], a result, an operand; with binders that name each other and the
    variables around them.  None needs a lambda invoked in place, but for an
    operand that branches. *)
From Stdlib Require Import List.
From Stdlib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
Import ListNotations.

Module InvokedLambdaStatements.

(** Two [let]s of matches binding the same names, one named after a field of
    the other. *)
Definition two_heads (l1 l2 : list nat) : nat :=
  let h := match l1 with h :: _ => h | [] => 7 end in
  let t := match l2 with h :: t => h + List.length t | [] => h end in
  h * 100 + t.

(** Pairs taken apart under names the function has. *)
Definition shadowed_pairs (a b : nat) (p q : nat * nat) : nat :=
  let x := let (a, b) := p in a * b in
  let y := let (a, b) := q in a + b + x in
  a * 1000 + b * 100 + x * 10 + y.

(** A [let] nested in the value of another, in a branch. *)
Definition nested_lets (b : bool) (l : list nat) : nat :=
  let r :=
    if b then
      let r := match l with [] => 1 | x :: _ => let y := x + 1 in y * y end in
      r + r
    else 0
  in
  r + List.length l.

(** A local fixpoint applied where its result is an operand. *)
Definition counted (l : list nat) : nat :=
  (fix go (l : list nat) : nat := match l with [] => 0 | x :: r => x + go r end) l + 1.

(** An accumulator that is itself on one path. *)
Fixpoint kept (n : nat) (l : list nat) (acc : nat -> nat) : nat :=
  match l with
  | [] => acc n
  | x :: r => kept n r (match x with O => acc | S k => fun y => acc y + k end)
  end.

(** A constant whose initialiser takes statements. *)
Definition constant : nat :=
  let l := [4; 6] in
  (fix go (l : list nat) : nat := match l with [] => 0 | x :: r => x + go r end) l.

Import ITreeNotations.
Local Open Scope itree_scope.

(** A match after an effect, returned and discarded. *)
Definition said (b : bool) (l : list nat) : itree ioE nat :=
  (if b then print_endline "yes"%pstring else Ret tt);;
  match l with
  | [] => print_endline "none"%pstring;; Ret 0
  | x :: _ => Ret x
  end.

End InvokedLambdaStatements.

Crane Extraction "invoked_lambda_statements" InvokedLambdaStatements.
