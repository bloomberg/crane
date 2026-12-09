(** Crane bug: under Set Crane Loopify, a function that binds
    [p := build f n l], matches on [snd p] and then uses [fst p] in a
    branch is extracted so that [p] is used after it was moved; the
    result reads a moved-from list or tree.  Expected: [size] of the
    tree built from [1..5] is 5 and the leftover list is empty. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.NatInt.
From Stdlib Require Import Lists.List Nat. Import ListNotations.

Module LoopifySndThenMoved.
Inductive tree := Leaf : tree | Node : tree -> nat -> tree -> tree.

Fixpoint size (t : tree) : nat :=
  match t with Leaf => 0 | Node a _ b => size a + S (size b) end.

Fixpoint build (fuel n : nat) (l : list nat) : tree * list nat :=
  match fuel with
  | O => (Leaf, l)
  | S f =>
      match n with
      | O => (Leaf, l)
      | S m =>
          let p := build f (Nat.div2 n) l in
          match snd p with
          | [] => (fst p, [])
          | x :: l1 =>
              let q := build f (m - Nat.div2 n) l1 in
              (Node (fst p) x (fst q), snd q)
          end
      end
  end.

Definition result : nat * nat :=
  let r := build 5 5 [1; 2; 3; 4; 5] in (size (fst r), length (snd r)).
End LoopifySndThenMoved.

Set Crane Loopify.
Crane Extraction "loopify_snd_then_moved" LoopifySndThenMoved.
