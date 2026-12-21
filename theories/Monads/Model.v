(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   What the models of effects have in common besides [Spec.v]: lists with an
   element replaced, and strings as lists of bytes.

   Not extracted.
*)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString Lia ZifyUint63.
From Crane Require Import Monads.ITree.
From Crane Require Export Monads.Spec.
Import ListNotations.
Local Abbreviation length := List.length.

(** * Lists *)

(** [l] with [x] for its element number [i], if it has one. *)
Fixpoint replace {A} (i : nat) (x : A) (l : list A) : list A :=
  match l, i with
  | [], _ => []
  | _ :: l, O => x :: l
  | y :: l, S i => y :: replace i x l
  end.

Lemma length_replace {A} (l : list A) : forall i x, length (replace i x l) = length l.
Proof. induction l as [| y l IH]; intros [| i] x; cbn; auto. Qed.

Lemma nth_error_replace_eq {A} (l : list A) : forall i x, i < length l -> nth_error (replace i x l) i = Some x.
Proof. induction l as [| y l IH]; intros [| i] x Hi; cbn in *; try lia; auto. apply IH. lia. Qed.

Lemma nth_error_replace_ne {A} (l : list A) : forall i j x, i <> j -> nth_error (replace i x l) j = nth_error l j.
Proof. induction l as [| y l IH]; intros [| i] [| j] x Hij; cbn; auto; try lia. Qed.

Lemma replace_replace {A} (l : list A) : forall i x y, replace i x (replace i y l) = replace i x l.
Proof. induction l as [| z l IH]; intros [| i] x y; cbn; f_equal; auto. Qed.

Lemma replace_same {A} (l : list A) : forall i x, nth_error l i = Some x -> replace i x l = l.
Proof. induction l as [| y l IH]; intros [| i] x Hi; cbn in *; try discriminate; f_equal; auto. congruence. Qed.

Lemma replace_last {A} (l : list A) x y : replace (length l) x (l ++ [y]) = l ++ [x].
Proof. induction l; cbn; f_equal; auto. Qed.

(** * Bytes *)

(** Bytes in a file or on their way, each from 0 to 255. *)
Abbreviation bytes := (list int).

Fixpoint same_bytes (a b : bytes) : bool :=
  match a, b with
  | [], [] => true
  | x :: a, y :: b => (PrimInt63.eqb x y && same_bytes a b)%bool
  | _, _ => false
  end.
Lemma same_bytes_spec a : forall b, same_bytes a b = true <-> a = b.
Proof.
  induction a as [| x a IH]; intros [| y b]; cbn; try (split; [ discriminate | discriminate ]); [ tauto |].
  rewrite Bool.andb_true_iff, IH, Uint63.eqb_spec. split; [ intros [-> ->]; reflexivity | intros [= -> ->]; auto ].
Qed.

(** The bytes of [c] before its first newline. *)
Fixpoint first_line (c : bytes) : bytes :=
  match c with
  | [] => []
  | b :: c => if PrimInt63.eqb b 10 then [] else b :: first_line c
  end.

(** The [nat] equal to [n]. *)
Definition nat_of (n : int) : nat := Z.to_nat (Uint63.to_Z n).
(** The [int] equal to [n], below 2^63. *)
Definition int_of (n : nat) : int := Uint63.of_Z (Z.of_nat n).

(** How many bytes a read asked for [n] may answer with: what a [string]
    holds. *)
Definition read_count (n : int) : nat :=
  nat_of (if PrimInt63.leb n PrimString.max_length then n else PrimString.max_length).

(** The [count] bytes of [c] from the one numbered [n], or as many as there
    are. *)
Definition slice (n count : nat) (c : bytes) : bytes := firstn count (skipn n c).
#[local] Arguments Uint63.to_Z : simpl never.
#[local] Arguments Uint63.of_Z : simpl never.
#[local] Arguments nat_of : simpl never.
#[local] Arguments int_of : simpl never.
#[local] Arguments read_count : simpl never.

Lemma nat_of_int_of n : (Z.of_nat n < Uint63.wB)%Z -> nat_of (int_of n) = n.
Proof. intros Hn. unfold nat_of, int_of. rewrite Uint63.of_Z_spec, Z.mod_small by lia. lia. Qed.

Lemma int_of_nat_of n : int_of (nat_of n) = n.
Proof.
  unfold nat_of, int_of. pose proof (Uint63.to_Z_bounded n). rewrite Z2Nat.id by lia. apply Uint63.of_to_Z.
Qed.

(** Integers against [nat]s, below 2^63. *)
Lemma nat_of_length s : nat_of (PrimString.length s) = length (to_list s).
Proof. exact (length_spec s). Qed.

Lemma nat_of_add a b : (Uint63.to_Z a + Uint63.to_Z b < Uint63.wB)%Z -> nat_of (PrimInt63.add a b) = nat_of a + nat_of b.
Proof.
  intros Hab. pose proof (Uint63.to_Z_bounded a). pose proof (Uint63.to_Z_bounded b).
  unfold nat_of. rewrite Uint63.add_spec, Z.mod_small, Z2Nat.inj_add; tauto || lia.
Qed.

Lemma nat_of_sub a b : nat_of b <= nat_of a -> nat_of (PrimInt63.sub a b) = nat_of a - nat_of b.
Proof.
  intros Hab. pose proof (Uint63.to_Z_bounded a) as Ha. pose proof (Uint63.to_Z_bounded b) as Hb.
  unfold nat_of in *. rewrite <- Z2Nat.inj_le in Hab by tauto.
  rewrite Uint63.sub_spec, Z.mod_small, Z2Nat.inj_sub; tauto || lia.
Qed.

Lemma leb_nat a b : PrimInt63.leb a b = (nat_of a <=? nat_of b).
Proof.
  pose proof (Uint63.to_Z_bounded a) as Ha. pose proof (Uint63.to_Z_bounded b) as Hb.
  apply Bool.eq_true_iff_eq. rewrite Uint63.leb_spec, Nat.leb_le. unfold nat_of. apply Z2Nat.inj_le; tauto.
Qed.

Lemma to_Z_nat_of a : Uint63.to_Z a = Z.of_nat (nat_of a).
Proof. pose proof (Uint63.to_Z_bounded a). unfold nat_of. symmetry. apply Z2Nat.id. tauto. Qed.

(** The bytes of a string are bytes. *)
Lemma to_list_valid s : Forall char63_valid (to_list s).
Proof. apply to_list_char63_valid. Qed.

Lemma length_to_list s : Z.of_nat (length (to_list s)) = Uint63.to_Z (PrimString.length s).
Proof.
  pose proof (length_spec s) as Hs. pose proof (Uint63.to_Z_bounded (PrimString.length s)).
  unfold to_nat in Hs. rewrite <- Hs. apply Z2Nat.id. tauto.
Qed.

Lemma firstn_valid n c : Forall char63_valid c -> Forall char63_valid (firstn n c).
Proof. intros Hc. rewrite <- (firstn_skipn n c) in Hc. apply Forall_app in Hc. apply Hc. Qed.

Lemma skipn_valid n c : Forall char63_valid c -> Forall char63_valid (skipn n c).
Proof. intros Hc. rewrite <- (firstn_skipn n c) in Hc. apply Forall_app in Hc. apply Hc. Qed.

Lemma length_slice n count (c : bytes) : length (slice n count c) = Nat.min count (length c - n).
Proof. unfold slice. rewrite length_firstn, length_skipn. reflexivity. Qed.

(** A slice is one slice after another. *)
Lemma slice_add n a b c : slice n (a + b) c = slice n a c ++ slice (n + a) b c.
Proof.
  unfold slice. replace (skipn (n + a) c) with (skipn a (skipn n c)) by (rewrite skipn_skipn; f_equal; lia).
  generalize (skipn n c). induction a as [| a IH]; intros [| x l]; cbn; auto.
  - now rewrite firstn_nil.
  - now rewrite IH.
Qed.

(** A block is few enough bytes for a string. *)
Lemma read_count_block count : (Z.of_nat (nat_of count) <= 65536)%Z -> read_count count = nat_of count.
Proof.
  intros Hcount. unfold read_count. replace (PrimInt63.leb count PrimString.max_length) with true; [ reflexivity |].
  symmetry. apply Uint63.leb_spec. change (Uint63.to_Z PrimString.max_length) with 16777211%Z.
  pose proof (Uint63.to_Z_bounded count). unfold nat_of in Hcount. rewrite Z2Nat.id in Hcount; tauto || lia.
Qed.

(** So reading it gives the bytes there. *)
Lemma read_block c n count :
  Forall char63_valid c -> (Z.of_nat count <= 65536)%Z -> to_list (of_list (slice n count c)) = slice n count c.
Proof.
  intros Hc Hcount. apply to_of_list.
  - apply firstn_valid, skipn_valid, Hc.
  - rewrite length_slice. change (Uint63.to_Z PrimString.max_length) with 16777211%Z. lia.
Qed.
