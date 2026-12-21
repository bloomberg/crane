(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   What the models of effects have in common besides [Model/Spec.v]: lists with an
   element replaced, and strings as lists of bytes ([Bytes.v]).

   Not extracted.
*)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString Lia ZifyUint63.
From Crane Require Import Monad.ITree.
From Crane Require Export Model.Spec Utils.Bytes.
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
