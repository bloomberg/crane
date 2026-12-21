(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Pure models of effects, and proofs in them.

   A model of an event family [E] says what each event does to a world [W], an
   ordinary value: an instance of [Modelled W E].  [FileModel.v] has a world of
   files, [NetModel.v] one of connections, and a program with both effects has
   the pair of them ([model_fst], [model_snd]).

   [run] interprets a program in a world, and [exec] computes what [run] says,
   so that a program can be tried out inside Rocq.

   [spec t w Q] says that [t], run in the world [w], ends in a world and with
   a result satisfying [Q].  A proof follows the program: [spec_bind] at a
   [;;], [spec_ret] at a [Ret], [spec_iter] at a loop, and at an operation its
   rule, or [spec_perform], which gives what the model computes.  A program
   that ends in a given world can also just be run, by [spec_exec].

   Not extracted.
*)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString Lia ZifyUint63 Wf_nat.
From ITree Require Import ITree ITreeFacts Basics.Basics Events.State Events.StateFacts.
From Crane Require Import Monads.ITree.
Import ListNotations.
Local Abbreviation length := List.length.

(** * Models *)

(** What an event of the family [E] does to a world, and its answer; [None]
    where it waits for something that will never come, or where nothing is
    promised of it. *)
Class Modelled (W : Type) (E : Type -> Type) : Type :=
  perform : forall T : Type, E T -> W -> option (W * T).
Arguments perform {W E _ T} e w.

(** The model of events that never wait. *)
Definition total {W : Type} {E : Type -> Type} (h : forall T, E T -> W -> W * T) : Modelled W E :=
  fun T e w => Some (h T e w).

(** The model of events that do [h] where [foretold], and promise nothing
    elsewhere. *)
Definition promised {W : Type} {E : Type -> Type} (foretold : forall T, E T -> W -> bool) (h : forall T, E T -> W -> W * T)
  : Modelled W E :=
  fun T e w => if foretold T e w then Some (h T e w) else None.

(** An event of either of two families. *)
#[export] Instance sum_model {W : Type} {E F : Type -> Type} `{Modelled W E} `{Modelled W F} : Modelled W (E +' F) :=
  fun T e =>
    match e with
    | inl1 e => perform e
    | inr1 e => perform e
    end.

(** Events on one of two worlds side by side. *)
#[export] Instance model_fst {W W' : Type} {E : Type -> Type} `{Modelled W E} : Modelled (W * W') E | 10 :=
  fun T e w => option_map (fun r => ((fst r, snd w), snd r)) (perform e (fst w)).
#[export] Instance model_snd {W W' : Type} {E : Type -> Type} `{Modelled W' E} : Modelled (W * W') E | 10 :=
  fun T e w => option_map (fun r => ((fst w, fst r), snd r)) (perform e (snd w)).

Section Run.
Context {W : Type} {E : Type -> Type} `{Modelled W E}.

(** Events as computations on the world, with none left to perform: one that
    waits forever is a computation without end. *)
Definition handle_event : forall T, E T -> Monads.stateT W (itree void1) T :=
  fun T e w => match perform e w with Some r => ITreeDefinition.Ret r | None => ITree.spin end.

(** The program [t] in the world [w]: the world it leaves and its result, if
    it ends. *)
Definition run {A} (t : itree E A) (w : W) : itree void1 (W * A) := interp_state handle_event t w.

(** [run], computed: [None] if [t] takes more than [fuel] steps, or waits
    forever. *)
Fixpoint exec {A} (fuel : nat) (t : itree E A) (w : W) : option (W * A) :=
  match fuel with
  | O => None
  | S fuel =>
    match observe t with
    | RetF a => Some (w, a)
    | TauF t => exec fuel t w
    | VisF e k => match perform e w with Some (w, x) => exec fuel (k x) w | None => None end
    end
  end.

End Run.

(** An event of [D] does in a larger family [E] what it does in [D]. *)
Class Performs (W : Type) (D E : Type -> Type) `{D -< E} `{Modelled W D} `{Modelled W E} : Prop :=
  performs : forall T (e : D T) w, perform (subevent T e) w = perform e w.

#[export] Instance performs_id {W E} `{Modelled W E} : Performs W E E.
Proof. intros T e w. reflexivity. Qed.
#[export] Instance performs_inl {W D E F} `{Performs W D E} `{Modelled W F} : Performs W D (E +' F).
Proof. intros T e w. exact (@performs W D E _ _ _ _ T e w). Qed.
#[export] Instance performs_inr {W D E F} `{Performs W D F} `{Modelled W E} : Performs W D (E +' F).
Proof. intros T e w. exact (@performs W D F _ _ _ _ T e w). Qed.

(** * Rules for programs *)

Section Spec.
Context {W : Type} {E : Type -> Type} `{Modelled W E}.

(** [t], run in [w], ends in a world and with a result satisfying [Q]. *)
Definition spec {A} (t : itree E A) (w : W) (Q : W -> A -> Prop) : Prop :=
  exists w' a, run t w ≈ ITreeDefinition.Ret (w', a) /\ Q w' a.

(** A pure value leaves the world as it is. *)
Lemma spec_ret {A} (a : A) w (Q : W -> A -> Prop) : Q w a -> spec (Ret a) w Q.
Proof.
  intros HQ. exists w, a. split; [| exact HQ ]. unfold run, Ret. rewrite interp_state_ret. reflexivity.
Qed.

(** Sequencing: what the first step ends with is what the second starts
    from. *)
Lemma spec_bind {A B} (t : itree E A) (k : A -> itree E B) w Q :
  spec t w (fun w' a => spec (k a) w' Q) -> spec (ITree.bind t k) w Q.
Proof.
  intros (w1 & a & Ht & w2 & b & Hk & HQ). exists w2, b. split; [| exact HQ ].
  unfold run in *. rewrite interp_state_bind, Ht, bind_ret_l. exact Hk.
Qed.

(** Consequence: a postcondition may be weakened. *)
Lemma spec_weaken {A} (t : itree E A) w (Q Q' : W -> A -> Prop) :
  (forall w' a, Q w' a -> Q' w' a) -> spec t w Q -> spec t w Q'.
Proof. intros HQ (w' & a & Ht & Ha). exists w', a. auto. Qed.

(** A program may be replaced by an equivalent one. *)
Lemma spec_eutt {A} (t t' : itree E A) w Q : t ≈ t' -> spec t' w Q -> spec t w Q.
Proof.
  intros Ht (w' & a & Hr & HQ). exists w', a. split; [| exact HQ ]. unfold run in *. rewrite Ht. exact Hr.
Qed.

(** Any event does what the model says, and one that waits forever is not to
    be reached. *)
Lemma spec_perform {D A} `{D -< E} `{Modelled W D} `{!Performs W D E} (e : D A) w (Q : W -> A -> Prop) :
  match perform e w with Some (w', a) => Q w' a | None => False end -> spec (embed e) w Q.
Proof.
  intros HQ. destruct (perform e w) as [[w' a] |] eqn:He; [| destruct HQ ]. exists w', a. split; [| exact HQ ].
  unfold run, embed, Embeddable_itree. rewrite interp_state_trigger. unfold handle_event.
  rewrite performs, He. reflexivity.
Qed.

(** A loop, with an invariant [I n] on its state and the world: [n] bounds the
    steps to come, and each step that goes on makes it smaller. *)
Lemma spec_iter_within {S A} (step : S -> itree E (S + A)) (I : nat -> S -> W -> Prop) Q :
  (forall n s w, I n s w ->
     spec (step s) w (fun w' r =>
       match r with inl s' => exists m, m < n /\ I m s' w' | inr a => Q w' a end)) ->
  forall n s w, I n s w -> spec (ITree.iter step s) w Q.
Proof.
  intros Hstep n. induction n as [n IH] using lt_wf_ind. intros s w HI.
  eapply spec_eutt; [ rewrite unfold_iter; reflexivity |].
  apply spec_bind. eapply spec_weaken; [| apply Hstep, HI ]. intros w' [s' | a] Hr; cbn beta iota.
  - destruct Hr as (m & Hm & HI'). eapply spec_eutt; [ apply tau_eutt |]. eapply IH; eauto.
  - apply spec_ret. exact Hr.
Qed.

(** The same where a [measure] of the state is that bound. *)
Lemma spec_iter {S A} (step : S -> itree E (S + A)) (I : S -> W -> Prop) (measure : S -> nat) Q :
  (forall s w, I s w ->
     spec (step s) w (fun w' r =>
       match r with inl s' => I s' w' /\ measure s' < measure s | inr a => Q w' a end)) ->
  forall s w, I s w -> spec (ITree.iter step s) w Q.
Proof.
  intros Hstep s w HI. apply (spec_iter_within step (fun n s w => n = measure s /\ I s w) Q) with (n := measure s); [| auto ].
  intros n s1 w1 [-> H1]. eapply spec_weaken; [| apply Hstep, H1 ]. intros w' [s' | a]; [| auto ].
  intros [H2 Hlt]. eauto.
Qed.

(** A program that runs to its end satisfies what the end does. *)
Lemma spec_exec {A} (fuel : nat) (t : itree E A) w (Q : W -> A -> Prop) :
  match exec fuel t w with Some (w', a) => Q w' a | None => False end -> spec t w Q.
Proof.
  revert t w. induction fuel as [| fuel IH]; intros t w; [ intros [] |]. cbn [exec].
  intros Hr. eapply spec_eutt; [ rewrite (itree_eta t); reflexivity |]. revert Hr.
  destruct (observe t) as [a | t' | X e k]; intros Hr.
  - apply (spec_ret a). exact Hr.
  - eapply spec_eutt; [ apply tau_eutt |]. apply IH. exact Hr.
  - destruct (perform e w) as [[w1 x] |] eqn:He; [| destruct Hr ]. destruct (IH _ _ Hr) as (w2 & a & Hk & HQ).
    exists w2, a. split; [| exact HQ ].
    unfold run in *. rewrite interp_state_vis. unfold handle_event at 1. rewrite He.
    rewrite bind_ret_l, tau_eutt. exact Hk.
Qed.

End Spec.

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
