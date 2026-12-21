(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Total-correctness specifications for programs using random numbers, in the
   model of [RandomModel.v].  [Model.v] has [spec] and the rules every program
   shares.

   The rules say which numbers an operation may answer with, whatever is
   drawn.  That those of a range are equally likely is [equally_many]: each is
   made from as many of the numbers that may be drawn.

   A number in a range may take any number of draws: that it takes finitely
   many is for a sequence that is [fair], not for one that is all big numbers
   from some point on.

   Not extracted.
*)
From Corelib Require Import PrimInt63 PrimString PrimArray.
From Stdlib Require Import List ZArith Uint63 PString PArray Lia ZifyUint63 Permutation FinFun.
From Crane Require Import Monads.ITree Monads.RandomDefs Monads.RandomModel.
Import ListNotations.
Local Abbreviation length := List.length.
#[local] Arguments Uint63.to_Z : simpl never.
#[local] Arguments Uint63.of_Z : simpl never.
#[local] Arguments nat_of : simpl never.
#[local] Arguments int_of : simpl never.
#[local] Arguments read_count : simpl never.

(** * Equal chances *)

(** Numbers up to [last_fair n] fill a whole number of times [n]. *)
Lemma last_fair_spec n : (0 < to_Z n)%Z -> (to_Z (last_fair n) + 1 = to_Z n * (wB / to_Z n))%Z.
Proof.
  intros Hn. pose proof (to_Z_bounded n) as Hb. unfold last_fair.
  set (m := 9223372036854775807%uint63). assert (Hm : to_Z m = (wB - 1)%Z) by reflexivity.
  assert (Hr : (0 <= (wB - 1) mod to_Z n < to_Z n)%Z) by (apply Z.mod_pos_bound; exact Hn).
  assert (Hinner : to_Z (PrimInt63.add (PrimInt63.mod m n) 1) = ((wB - 1) mod to_Z n + 1)%Z).
  { rewrite add_spec, mod_spec, Hm. change (to_Z 1) with 1%Z. apply Z.mod_small. lia. }
  assert (Hrem : to_Z (PrimInt63.mod (PrimInt63.add (PrimInt63.mod m n) 1) n) = (wB mod to_Z n)%Z).
  { rewrite mod_spec, Hinner, Z.add_mod_idemp_l by lia. reflexivity. }
  assert (Hr' : (0 <= wB mod to_Z n < to_Z n)%Z) by (apply Z.mod_pos_bound; exact Hn).
  rewrite Uint63.sub_spec, Hrem, Hm, Z.mod_small by lia.
  pose proof (Z.div_mod wB (to_Z n)). lia.
Qed.

(** Each [v] below [n] is the remainder of as many of the numbers that
    [random_below g n] accepts: [wB / n] of them, [wB] being 2^63.  So it is as
    likely as any other, where each number drawn is. *)
Theorem equally_many n v : (0 <= v < to_Z n)%Z ->
  forall x, (0 <= x <= to_Z (last_fair n) /\ x mod to_Z n = v <-> exists q, 0 <= q < wB / to_Z n /\ x = to_Z n * q + v)%Z.
Proof.
  intros Hv x. pose proof (last_fair_spec n ltac:(lia)) as Hlast. split.
  - intros [Hx Hmod]. exists (x / to_Z n)%Z. pose proof (Z.div_mod x (to_Z n)) as Hd. split; [| lia ].
    split; [ apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; lia.
  - intros (q & Hq & ->). split; [ nia |].
    rewrite Z.mul_comm, Z.add_comm, Z.mod_add by lia. now apply Z.mod_small.
Qed.

(** There is always another number in the lower half to come. *)
Definition fair (numbers : nat -> int) : Prop := forall k, exists j, (to_Z (numbers (k + j)%nat) < 2 ^ 62)%Z.

(** One in the lower half is accepted. *)
Lemma lower_half n x : (0 < to_Z n)%Z -> (to_Z x < 2 ^ 62)%Z -> PrimInt63.leb x (last_fair n) = true.
Proof.
  intros Hn Hx. apply leb_spec. pose proof (last_fair_spec n Hn) as Hlast.
  pose proof (Z.div_mod wB (to_Z n)). pose proof (Z.mod_pos_bound wB (to_Z n) Hn).
  pose proof (to_Z_bounded n). change (2 ^ 62)%Z with 4611686018427387904%Z in Hx.
  change wB with 9223372036854775808%Z in *.
  assert (1 <= 9223372036854775808 / to_Z n)%Z by (apply Z.div_le_lower_bound; lia).
  nia.
Qed.

(** [x] is made of the first of the [upcoming] numbers that is accepted, the
    one [k] draws from now. *)
Definition first_fair (n : int) (upcoming : nat -> int) (k : nat) (x : int) : Prop :=
  (forall i, i < k -> PrimInt63.leb (upcoming i) (last_fair n) = false) /\
  PrimInt63.leb (upcoming k) (last_fair n) = true /\
  x = PrimInt63.mod (upcoming k) n.

Lemma first_fair_below n upcoming k x : (0 < to_Z n)%Z -> first_fair n upcoming k x -> (to_Z x < to_Z n)%Z.
Proof. intros Hn (_ & _ & ->). rewrite mod_spec. now apply Z.mod_pos_bound. Qed.

(** * Drawing *)

Lemma after_0 s : after s 0 = s.
Proof. destruct s. unfold after. cbn. now rewrite Nat.add_0_r. Qed.
Lemma after_after s a b : after (after s a) b = after s (a + b).
Proof. unfold after. cbn. now rewrite Nat.add_assoc. Qed.
Lemma upcoming_after s a b : upcoming (after s a) b = upcoming s (a + b).
Proof. unfold upcoming. cbn. now rewrite Nat.add_assoc. Qed.

(** [w] after [k] draws from [g], which is [s]. *)
Definition drew (g : generator) (s : source) (k : nat) (w : world) : world := set_source g (after s k) w.
(** [w] after [k] draws from the system. *)
Definition drew_system (k : nat) (w : world) : world := set_system (after (system w) k) w.

Lemma drew_0 g s w : source_of w g = Some s -> drew g s 0 w = w.
Proof.
  destruct g as [i], w as [q l y]. cbn. intros Hs. unfold drew. rewrite after_0. cbn. now rewrite replace_same.
Qed.
Lemma drew_system_0 w : drew_system 0 w = w.
Proof. unfold drew_system. rewrite after_0. now destruct w. Qed.
Lemma source_of_drew g s k w : source_of w g = Some s -> source_of (drew g s k w) g = Some (after s k).
Proof.
  destruct g as [i]. cbn. intros Hs. apply nth_error_replace_eq, nth_error_Some. congruence.
Qed.
Lemma drew_drew g s a b w : drew g (after s a) b (drew g s a w) = drew g s (a + b) w.
Proof. destruct g as [i]. unfold drew. cbn. now rewrite replace_replace, after_after. Qed.

Section Rules.
Context {E : Type -> Type} `{Modelled world E} `{randomE -< E} `{!Performs world randomE E}.

Lemma spec_new_generator seed w (Q : world -> generator -> Prop) :
  Q {| sequence := sequence w; generators := generators w ++ [{| numbers := sequence w seed; drawn := 0 |}]; system := system w |}
    (model_generator (length (generators w))) ->
  spec (new_generator seed) w Q.
Proof. intros HQ. now apply spec_perform. Qed.

Lemma spec_random_int g s w (Q : world -> int -> Prop) :
  source_of w g = Some s -> Q (drew g s 1 w) (upcoming s 0) -> spec (random_int g) w Q.
Proof. intros Hs HQ. apply spec_perform. cbn. now rewrite Hs. Qed.

Lemma spec_system_int w (Q : world -> int -> Prop) :
  Q (drew_system 1 w) (upcoming (system w) 0) -> spec system_int w Q.
Proof. intros HQ. now apply spec_perform. Qed.

(** Drawing until one is accepted, from any source: [world_after k] is the
    world after [k] draws. *)
Lemma spec_draws (draw : itree E int) n (world_after : nat -> world) upcoming (Q : world -> int -> Prop) :
  (forall k (R : world -> int -> Prop), R (world_after (S k)) (upcoming k) -> spec draw (world_after k) R) ->
  (exists k, PrimInt63.leb (upcoming k) (last_fair n) = true) ->
  (forall k x, first_fair n upcoming k x -> Q (world_after (S k)) x) ->
  spec (ITree.iter (fun _ : unit => ITree.bind draw (fun x => Ret (reduce n x))) tt) (world_after 0) Q.
Proof.
  intros Hdraw [last Hlast] HQ.
  apply (spec_iter_within _ (fun m _ w => exists k, w = world_after k /\ k + m = last /\
      (forall i, i < k -> PrimInt63.leb (upcoming i) (last_fair n) = false))) with (n := last).
  2: { exists 0. repeat split. intros i Hi. now apply Nat.nlt_0_r in Hi. }
  intros m _ w (k & -> & Hk & Hbefore). apply spec_bind, Hdraw, spec_ret. unfold reduce.
  destruct (PrimInt63.leb (upcoming k) (last_fair n)) eqn:Hthis.
  - apply HQ. repeat split; assumption.
  - assert (Hne : k <> last) by congruence.
    exists (m - 1). split; [ lia |]. exists (S k). split; [ reflexivity |]. split; [ lia |].
    intros i Hi. destruct (Nat.eq_dec i k) as [-> |]; [ exact Hthis | apply Hbefore; lia ].
Qed.

Lemma fair_accepts n s : (0 < to_Z n)%Z -> fair (numbers s) -> exists k, PrimInt63.leb (upcoming s k) (last_fair n) = true.
Proof. intros Hn Hfair. destruct (Hfair (drawn s)) as [k Hk]. exists k. now apply lower_half. Qed.

(** [random_below g n] answers with the remainder of the first number it
    accepts, and only draws from [g]. *)
Theorem random_below_correct g n s w :
  source_of w g = Some s -> fair (numbers s) -> (0 < to_Z n)%Z ->
  spec (random_below g n) w (fun w' x => exists k, w' = drew g s (S k) w /\ first_fair n (upcoming s) k x).
Proof.
  intros Hs Hfair Hn. unfold random_below.
  replace (PrimInt63.eqb n 0) with false.
  2: { symmetry. apply eqb_false_spec. intros ->. now apply Z.lt_irrefl in Hn. }
  rewrite <- (drew_0 g s w Hs) at 1.
  apply (spec_draws (random_int g) n (fun k => drew g s k w) (upcoming s)).
  - intros k R HR. eapply spec_random_int; [ now apply source_of_drew |].
    rewrite drew_drew, upcoming_after, Nat.add_0_r, Nat.add_1_r. exact HR.
  - now apply fair_accepts.
  - eauto.
Qed.

Theorem system_below_correct n w :
  fair (numbers (system w)) -> (0 < to_Z n)%Z ->
  spec (system_below n) w (fun w' x => exists k, w' = drew_system (S k) w /\ first_fair n (upcoming (system w)) k x).
Proof.
  intros Hfair Hn. unfold system_below.
  replace (PrimInt63.eqb n 0) with false.
  2: { symmetry. apply eqb_false_spec. intros ->. now apply Z.lt_irrefl in Hn. }
  rewrite <- (drew_system_0 w) at 1.
  apply (spec_draws system_int n (fun k => drew_system k w) (upcoming (system w))).
  - intros k R HR. apply spec_system_int. unfold drew_system in *. cbn [system set_system] in *.
    rewrite after_after, upcoming_after, Nat.add_0_r, Nat.add_1_r. exact HR.
  - now apply fair_accepts.
  - eauto.
Qed.

(** What most programs need of it: a number below [n]. *)
Corollary spec_random_below g n s w (Q : world -> int -> Prop) :
  source_of w g = Some s -> fair (numbers s) -> (0 < to_Z n)%Z ->
  (forall k x, (to_Z x < to_Z n)%Z -> Q (drew g s k w) x) -> spec (random_below g n) w Q.
Proof.
  intros Hs Hfair Hn HQ. eapply spec_weaken; [| eapply random_below_correct; eassumption ].
  intros w' x (k & -> & Hx). eapply HQ, first_fair_below; eassumption.
Qed.

Theorem random_between_correct g low high s w :
  source_of w g = Some s -> fair (numbers s) -> (to_Z low <= to_Z high)%Z ->
  spec (random_between g low high) w (fun w' x =>
    (to_Z low <= to_Z x <= to_Z high)%Z /\ exists k, w' = drew g s k w).
Proof.
  intros Hs Hfair Hle. unfold random_between. pose proof (to_Z_bounded low). pose proof (to_Z_bounded high).
  destruct (PrimInt63.leb high low) eqn:Heq.
  - apply leb_spec in Heq. apply spec_ret. split; [ lia |]. exists 0. symmetry. now apply drew_0.
  - assert (Hlt : (to_Z low < to_Z high)%Z).
    { destruct (Z.lt_ge_cases (to_Z low) (to_Z high)) as [| Hge]; [ assumption |].
      apply leb_spec in Hge. congruence. }
    assert (Hsub : to_Z (PrimInt63.sub high low) = (to_Z high - to_Z low)%Z)
      by (rewrite Uint63.sub_spec; apply Z.mod_small; lia).
    set (more := PrimInt63.add (PrimInt63.sub high low) 1).
    assert (Hmore : to_Z more = ((to_Z high - to_Z low + 1) mod wB)%Z)
      by (unfold more; rewrite add_spec, Hsub; reflexivity).
    destruct (PrimInt63.eqb more 0) eqn:Hz.
    + (* all there are *)
      apply eqb_spec in Hz. rewrite Hz in Hmore. change (to_Z 0) with 0%Z in Hmore.
      assert (Hall : (to_Z high - to_Z low + 1 = wB)%Z).
      { destruct (Z.eq_dec (to_Z high - to_Z low + 1) wB) as [| Hne]; [ assumption |].
        rewrite Z.mod_small in Hmore; lia. }
      eapply spec_random_int; [ exact Hs |]. pose proof (to_Z_bounded (upcoming s 0)). split; [ lia | eauto ].
    + assert (Hpos : to_Z more <> 0%Z).
      { intros H0'. apply eqb_false_spec in Hz. apply Hz, to_Z_inj. exact H0'. }
      assert (Hexact : to_Z more = (to_Z high - to_Z low + 1)%Z).
      { rewrite Hmore. apply Z.mod_small. split; [ lia |].
        destruct (Z.eq_dec (to_Z high - to_Z low + 1) wB) as [Heq' |]; [| lia ].
        rewrite Heq', Z.mod_same in Hmore by discriminate. contradiction. }
      apply spec_bind. eapply spec_random_below; [ exact Hs | exact Hfair | lia |].
      intros k x Hx. apply spec_ret. pose proof (to_Z_bounded x).
      rewrite add_spec, Z.mod_small by lia. split; [ lia | eauto ].
Qed.

Theorem choose_correct {A} g (a : array A) s w :
  source_of w g = Some s -> fair (numbers s) ->
  spec (choose g a) w (fun _ got =>
    match got with
    | Some x => exists i, (to_Z i < to_Z (PrimArray.length a))%Z /\ x = PrimArray.get a i
    | None => PrimArray.length a = 0%uint63
    end).
Proof.
  intros Hs Hfair. unfold choose. destruct (PrimInt63.eqb (PrimArray.length a) 0) eqn:Hz.
  - apply spec_ret. now apply eqb_spec.
  - apply spec_bind. eapply spec_random_below; [ exact Hs | exact Hfair | |].
    + pose proof (to_Z_bounded (PrimArray.length a)). apply eqb_false_spec in Hz.
      assert (to_Z (PrimArray.length a) <> 0%Z) by (intros H0'; now apply Hz, to_Z_inj). lia.
    + intros k x Hx. apply spec_ret. eauto.
Qed.

(** * Shuffling *)

(** The elements of an array, in order. *)
Definition elements {A} (a : array A) : list A :=
  map (fun i => PrimArray.get a (int_of i)) (seq 0 (nat_of (PrimArray.length a))).

Lemma length_elements {A} (a : array A) : length (elements a) = nat_of (PrimArray.length a).
Proof. unfold elements. now rewrite length_map, length_seq. Qed.

Lemma nat_of_lt a b : nat_of a < nat_of b <-> (to_Z a < to_Z b)%Z.
Proof. rewrite (to_Z_nat_of a), (to_Z_nat_of b). lia. Qed.

Lemma nth_error_elements {A} (a : array A) i :
  (to_Z i < to_Z (PrimArray.length a))%Z -> nth_error (elements a) (nat_of i) = Some (PrimArray.get a i).
Proof.
  intros Hi%nat_of_lt. unfold elements. rewrite nth_error_map, nth_error_seq.
  destruct (Nat.ltb_spec (nat_of i) (nat_of (PrimArray.length a))) as [_ | Hge];
    [| now apply Nat.lt_nge in Hi ].
  cbn. now rewrite int_of_nat_of.
Qed.

Lemma elements_set {A} (a : array A) i x :
  (to_Z i < to_Z (PrimArray.length a))%Z -> elements (PrimArray.set a i x) = replace (nat_of i) x (elements a).
Proof.
  intros Hi. apply nth_error_ext. intros k.
  destruct (Nat.lt_ge_cases k (nat_of (PrimArray.length a))) as [Hk | Hk].
  2: { rewrite !(proj2 (nth_error_None _ _)); [ reflexivity | |]; now rewrite ?length_replace, length_elements, ?length_set. }
  assert (Hback : nat_of (int_of k) = k).
  { apply nat_of_int_of. pose proof (to_Z_bounded (PrimArray.length a)) as Hb.
    rewrite (to_Z_nat_of (PrimArray.length a)) in Hb. lia. }
  assert (Hin : (to_Z (int_of k) < to_Z (PrimArray.length a))%Z) by (apply nat_of_lt; now rewrite Hback).
  rewrite <- Hback at 1. rewrite nth_error_elements by now rewrite length_set.
  destruct (Nat.eq_dec (nat_of i) k) as [Hik | Hik].
  - rewrite <- Hik, nth_error_replace_eq by (rewrite length_elements; now apply nat_of_lt).
    rewrite int_of_nat_of, get_set_same; [ reflexivity | now apply ltb_spec ].
  - rewrite nth_error_replace_ne by exact Hik. rewrite <- Hback at 2. rewrite nth_error_elements by exact Hin.
    rewrite get_set_other; [ reflexivity |]. intros ->. now apply Hik.
Qed.

(** Exchanging two elements keeps them all. *)
Lemma replace_exchange {A} (l : list A) i j x y :
  nth_error l i = Some x -> nth_error l j = Some y -> Permutation l (replace j x (replace i y l)).
Proof.
  intros Hi Hj. apply Permutation_nth_error. split; [ now rewrite !length_replace |].
  assert (Hil : i < length l) by (apply nth_error_Some; congruence).
  assert (Hjl : j < length l) by (apply nth_error_Some; congruence).
  exists (fun k => if Nat.eq_dec k j then i else if Nat.eq_dec k i then j else k). split.
  - intros a b. repeat destruct Nat.eq_dec; lia.
  - intros k. destruct (Nat.eq_dec k j) as [-> | Hkj].
    + now rewrite nth_error_replace_eq by now rewrite length_replace.
    + rewrite nth_error_replace_ne by lia. destruct (Nat.eq_dec k i) as [-> | Hki].
      * now rewrite nth_error_replace_eq.
      * now rewrite nth_error_replace_ne by lia.
Qed.

Lemma elements_exchange {A} (a : array A) i j :
  (to_Z i < to_Z (PrimArray.length a))%Z -> (to_Z j < to_Z (PrimArray.length a))%Z ->
  Permutation (elements a) (elements (exchange a i j)).
Proof.
  intros Hi Hj. unfold exchange. rewrite !elements_set by now rewrite ?length_set.
  apply replace_exchange; now apply nth_error_elements.
Qed.

(** [shuffle] keeps all the elements, and only draws from [g]. *)
Theorem shuffle_correct {A} g (a : array A) s w :
  source_of w g = Some s -> fair (numbers s) ->
  spec (shuffle g a) w (fun w' b => Permutation (elements a) (elements b) /\ exists k, w' = drew g s k w).
Proof.
  intros Hs Hfair. unfold shuffle.
  apply (spec_iter _ (fun sofar w' =>
      Permutation (elements a) (elements (snd sofar)) /\
      (to_Z (fst sofar) <= to_Z (PrimArray.length (snd sofar)))%Z /\ exists k, w' = drew g s k w)
    (fun sofar => nat_of (fst sofar))).
  2: { cbn. split; [ reflexivity |]. split; [ apply Z.le_refl |]. exists 0. symmetry. now apply drew_0. }
  intros [n b] w1 (Hperm & Hn & k & ->). cbn [fst snd] in *. unfold shuffle_step.
  destruct (PrimInt63.leb n 1) eqn:H1.
  - apply spec_ret. eauto.
  - assert (Hbig : (1 < to_Z n)%Z).
    { destruct (Z.lt_ge_cases 1 (to_Z n)) as [| Hge]; [ assumption |].
      change 1%Z with (to_Z 1) in Hge. apply leb_spec in Hge. congruence. }
    pose proof (to_Z_bounded n).
    assert (Hpred : to_Z (PrimInt63.sub n 1) = (to_Z n - 1)%Z)
      by (rewrite Uint63.sub_spec; change (to_Z 1) with 1%Z; apply Z.mod_small; lia).
    apply spec_bind. eapply spec_random_below;
      [ apply source_of_drew, Hs | exact Hfair | lia |].
    intros m i Hi. apply spec_ret. cbn [fst snd]. split.
    + split; [ rewrite Hperm; apply elements_exchange; lia |].
      split; [ unfold exchange; rewrite !length_set, Hpred; lia |].
      exists (k + m). apply drew_drew.
    + apply nat_of_lt. lia.
Qed.

End Rules.
