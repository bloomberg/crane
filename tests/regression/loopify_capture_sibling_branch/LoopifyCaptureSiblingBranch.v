(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug: a local fixpoint capturing a pattern variable was given the
    type a sibling branch binds under the same name.  Loopify typed what a
    frame saves from one flat list of every binding in the function, the
    first of a name winning, so the frame of [go] in [adopted] declared [r]
    at [lim], the [Tail] branch's, and the generated C++ did not compile:
    no viable conversion from [const bool] to [lim].

    [adopted]'s [go] calls back into [adopted], so one machine runs both.
    [separate]'s does not, and is given a machine of its own.  In [shadowed]
    the clash is with the function's own parameter. *)

From Stdlib Require Import List.
Import ListNotations.
From Crane Require Import Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.

Module LoopifyCaptureSiblingBranch.

(** In a module of their own, or the functions become methods of [q] and
    [src], and [adopted] is not one machine with its [go]. *)
Module T.
Inductive lim := Lim : nat -> lim | NoLim : lim.
Inductive q :=
| Tail : lim -> q
| With : bool -> list q -> q -> q.
Inductive src := Flat : lim -> src | Deep : nat -> list nat -> src.
End T.
Import T.

Fixpoint adopted (w : bool) (x : q) {struct x} : bool :=
  match x with
  | Tail r => match r with NoLim => w | Lim _ => false end
  | With r ws b =>
      let w1 := (fix go (env : bool) (xs : list q) : bool :=
                   match xs with
                   | nil => env
                   | cons y tl => go (if r then false else adopted env y) tl
                   end) w ws in
      adopted w1 b
  end.

Definition separate (s : src) : nat :=
  match s with
  | Flat r => match r with NoLim => 0 | Lim n => n end
  | Deep r l =>
      (fix go (xs : list nat) : nat :=
         match xs with
         | nil => r
         | cons y tl => y + (go tl + r)
         end) l
  end.

Fixpoint shadowed (r : lim) (x : q) {struct x} : nat :=
  match x with
  | Tail k => match r, k with Lim n, NoLim => n | _, Lim n => n | NoLim, NoLim => 7 end
  | With r0 ws b =>
      (fix go (r : bool) (xs : list q) : nat :=
         match xs with
         | nil => if r then 1 else 2
         | cons y tl => shadowed (Lim 5) y + go (if r then false else r0) tl
         end) r0 ws + shadowed r b
  end.

Definition leaf := Tail NoLim.
Definition cut := Tail (Lim 3).

Definition adopted_keeps : bool := adopted true (With false [leaf; leaf] leaf).
Definition adopted_drops : bool := adopted true (With true [leaf] leaf).
Definition adopted_nested : bool := adopted true (With false [leaf; With false [cut] leaf] leaf).
Definition separate_deep : nat := separate (Deep 10 [1; 2; 3]).
Definition separate_flat : nat := separate (Flat (Lim 4)).
Definition shadowed_sum : nat := shadowed (Lim 9) (With true [leaf; cut; With false [] cut] leaf).

Example adopted_keeps_eq : adopted_keeps = true. Proof. reflexivity. Qed.
Example adopted_drops_eq : adopted_drops = false. Proof. reflexivity. Qed.
Example adopted_nested_eq : adopted_nested = false. Proof. reflexivity. Qed.
Example separate_deep_eq : separate_deep = 46. Proof. reflexivity. Qed.
Example separate_flat_eq : separate_flat = 4. Proof. reflexivity. Qed.
Example shadowed_sum_eq : shadowed_sum = 24. Proof. reflexivity. Qed.

End LoopifyCaptureSiblingBranch.

Set Crane Loopify.
Crane Extraction "loopify_capture_sibling_branch" LoopifyCaptureSiblingBranch.
