(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A list's length counted by a tail-recursive loop, for code that is
    extracted: [List.length] recurses below its result, so its C++ keeps a
    stack of pending calls. *)

From Stdlib Require Import List Lia.
From Crane Require Import Extraction.

(** [n] plus the length of [xs]. *)
Fixpoint length_onto {A : Type} (n : nat) (xs : list A) : nat :=
  match xs with
  | nil => n
  | _ :: xs' => length_onto (S n) xs'
  end.

(** [length_onto] adds the length. *)
Lemma length_onto_spec {A : Type} (xs : list A) : forall n, length_onto n xs = n + length xs.
Proof. induction xs as [|x xs IH]; intros n; cbn [length_onto length]; [ lia | rewrite IH; lia ]. Qed.

(** A loop in C++ wherever it is used. *)
Crane Loopify length_onto.
