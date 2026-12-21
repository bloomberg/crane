(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** A list written out in full is built by its inductive's list factory,
    [T::of({...})], for a list-shaped inductive whose constructor holds
    the element first (a list) or the rest first (a snoc list).  A chain of
    fewer than three elements, or one holding a variable, is left as it is
    written.  The factory is generated only on the inductives built so. *)
From Stdlib Require Import List.
Import ListNotations.
From Crane Require Import Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.

Module ListLiteralFactory.

Inductive seq : Type :=
| Done : seq
| More : nat -> seq -> seq.

Inductive rseq : Type :=
| Start : rseq
| Then : rseq -> nat -> rseq.

(** A tree is not list-shaped: it gets no factory. *)
Inductive tree : Type :=
| Leaf : tree
| Node : tree -> nat -> tree -> tree.

Fixpoint seq_sum (s : seq) : nat :=
  match s with Done => 0 | More n r => n + seq_sum r end.

(** The elements in order, each weighted by its position from 1. *)
Fixpoint seq_weighted (k : nat) (s : seq) : nat :=
  match s with Done => 0 | More n r => k * n + seq_weighted (S k) r end.

Fixpoint rseq_to_seq (r : rseq) (acc : seq) : seq :=
  match r with Start => acc | Then r' n => rseq_to_seq r' (More n acc) end.

Definition long_seq : seq := More 1 (More 2 (More 3 (More 4 (More 5 Done)))).
Definition short_seq : seq := More 7 (More 8 Done).
Definition long_rseq : rseq := Then (Then (Then (Then Start 1) 2) 3) 4.
Definition nested : list (list nat) := [[1; 2; 3]; [4; 5; 6]; []; [7; 8; 9]].
Definition with_var (x : nat) : seq := More x (More 2 (More 3 Done)).
Definition small_tree : tree := Node Leaf 1 (Node Leaf 2 Leaf).

Definition long_weighted : nat := seq_weighted 1 long_seq.
Definition rseq_weighted : nat := seq_weighted 1 (rseq_to_seq long_rseq Done).
Definition short_sum : nat := seq_sum short_seq.
Definition var_sum (x : nat) : nat := seq_sum (with_var x).
Definition nested_sum : nat := fold_left (fun a l => fold_left Nat.add l a) nested 0.

End ListLiteralFactory.

Crane Extraction "list_literal_factory" ListLiteralFactory.
