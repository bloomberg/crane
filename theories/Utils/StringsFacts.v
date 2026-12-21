(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   What the operations of [StringsDefs.v] do, as facts of the bytes of a string
   ([PString.to_list]).

   Not extracted.
*)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString Lia ZifyUint63 Wellfounded.
From Crane Require Import Utils.Bytes Utils.StringsDefs.
Import ListNotations Str.
Local Abbreviation length := List.length.
(** Lists of bytes have elements of the type [char63], which is [int], or of
    [int]: tactics have to see them as one. *)
#[local] Ltac plain := change char63 with int in *.
#[local] Ltac size := plain; lia.
#[local] Arguments Uint63.to_Z : simpl never.
#[local] Arguments Uint63.of_Z : simpl never.
#[local] Arguments nat_of : simpl never.
#[local] Arguments int_of : simpl never.
#[local] Arguments to_list : simpl never.

(** * On lists of bytes *)

Lemma is_prefix_spec t : forall c, is_prefix t c = true <-> exists r, c = t ++ r.
Proof.
  induction t as [| a t IH]; intros c; cbn.
  - split; [ intros _; now exists c | reflexivity ].
  - destruct c as [| b c]; [ split; [ discriminate | now intros [r Hr] ] |].
    rewrite Bool.andb_true_iff, IH, Uint63.eqb_spec. split.
    + intros [-> [r ->]]. now exists r.
    + intros [r [= -> ->]]. split; [ reflexivity | now exists r ].
Qed.

(** Where [first_where] stops [p] holds, and nowhere before. *)
Lemma first_where_holds p c : first_where p c < length c -> p (skipn (first_where p c) c) = true.
Proof.
  induction c as [| b c IH]; cbn [first_where length]; [ size |].
  destruct (p (b :: c)) eqn:Hp; cbn [skipn]; [ now intros _ | intros Hlt; apply IH; size ].
Qed.
Lemma first_where_before p c : forall k, k < first_where p c -> p (skipn k c) = false.
Proof.
  induction c as [| b c IH]; cbn [first_where]; [ size |].
  destruct (p (b :: c)) eqn:Hp; [ size |]. intros [| k] Hk; [ exact Hp |]. apply IH. size.
Qed.

(** What [kept_where] drops, [p] holds of, and not of the last kept. *)
Lemma kept_where_spec p c :
  kept_where p c <= length c /\ Forall (fun b => p b = true) (skipn (kept_where p c) c) /\
  (kept_where p c = 0 \/ exists l b, firstn (kept_where p c) c = l ++ [b] /\ p b = false).
Proof.
  induction c as [| b c (Hle & Hdrop & Hlast)]; cbn [kept_where]; [ repeat split; auto |].
  destruct (kept_where p c) as [| n] eqn:Hn.
  - destruct (p b) eqn:Hb; cbn [length skipn firstn].
    + repeat split; [ size | now constructor | now left ].
    + repeat split; [ size | exact Hdrop | right; now exists [], b ].
  - cbn [length] in *. repeat split; [ size | exact Hdrop |]. right.
    destruct Hlast as [[=] | (l & x & Hl & Hx)]. exists (b :: l), x. split; [| exact Hx ].
    change (firstn (S (S n)) (b :: c)) with (b :: firstn (S n) c). now rewrite Hl.
Qed.

Lemma is_in_spec set b : is_in set b = true <-> In b set.
Proof.
  unfold is_in. rewrite existsb_exists. split.
  - intros (x & Hx & Heq). apply Uint63.eqb_spec in Heq. now subst x.
  - intros Hin. exists b. split; [ exact Hin | apply Uint63.eqb_refl ].
Qed.

(** The rest is a slice, and what is after it. *)
Lemma cut n m (c : bytes) : n <= m -> skipn n c = slice n (m - n) c ++ skipn m c.
Proof. intros Hnm. unfold slice. replace m with ((m - n) + n) at 2 by lia. rewrite <- skipn_skipn. now rewrite firstn_skipn. Qed.

(** * Bytes of the results *)

Lemma length_bound s : (Z.of_nat (length (to_list s)) <= 16777211)%Z.
Proof. rewrite length_to_list. exact (valid_length s). Qed.

Theorem eqb_spec a b : eqb a b = true <-> a = b.
Proof.
  unfold eqb. rewrite <- compare_eq. destruct (PrimString.compare a b); split; congruence.
Qed.

Theorem is_empty_spec s : is_empty s = true <-> s = ""%pstring.
Proof.
  unfold is_empty. rewrite Uint63.eqb_spec. split; [ apply length_0_empty | now intros -> ].
Qed.

Theorem starts_with_spec t s : starts_with t s = true <-> exists r, to_list s = to_list t ++ r.
Proof. apply is_prefix_spec. Qed.

Theorem ends_with_spec t s : ends_with t s = true <-> exists r, to_list s = r ++ to_list t.
Proof.
  unfold ends_with. rewrite is_prefix_spec. split; intros [r Hr].
  - exists (rev r). now rewrite <- (rev_involutive (to_list s)), Hr, rev_app_distr, rev_involutive.
  - exists (rev r). now rewrite Hr, rev_app_distr.
Qed.

Theorem to_list_between s i j :
  nat_of i <= nat_of j -> to_list (between s i j) = slice (nat_of i) (nat_of j - nat_of i) (to_list s).
Proof.
  intros Hij. unfold between, slice. rewrite sub_spec.
  change (to_nat (PrimInt63.sub j i)) with (nat_of (PrimInt63.sub j i)). now rewrite nat_of_sub.
Qed.

Theorem to_list_from s i : to_list (from s i) = skipn (nat_of i) (to_list s).
Proof.
  unfold from. rewrite sub_spec.
  change (to_nat (PrimInt63.sub ?a ?b)) with (nat_of (PrimInt63.sub a b)). change (to_nat i) with (nat_of i).
  destruct (Nat.le_gt_cases (nat_of i) (length (to_list s))) as [Hi | Hi].
  - rewrite nat_of_sub; rewrite nat_of_length; [| exact Hi ]. apply firstn_all2. now rewrite length_skipn.
  - rewrite skipn_all2 by (size). apply firstn_nil.
Qed.

Lemma nat_max_length : Z.of_nat (to_nat PrimString.max_length) = 16777211%Z.
Proof. exact (Z2Nat.id (Uint63.to_Z PrimString.max_length) ltac:(now apply Z.leb_le)). Qed.

(** ** Appending, up to the length a string has *)

Lemma to_list_append s t :
  (Z.of_nat (length (to_list s) + length (to_list t)) <= 16777211)%Z -> to_list (append s t) = to_list s ++ to_list t.
Proof.
  intros Hlen. unfold append. rewrite cat_spec. apply firstn_all2. rewrite length_app.
  pose proof nat_max_length. size.
Qed.
Lemma to_list_push s b :
  (Z.of_nat (length (to_list s)) < 16777211)%Z -> to_list (push s b) = to_list s ++ [PrimInt63.land b 255].
Proof.
  intros Hlen. change (push s b) with (append s (PrimString.make 1 b)).
  assert (Hb : to_list (PrimString.make 1 b) = [PrimInt63.land b 255]) by (rewrite make_spec; reflexivity).
  rewrite to_list_append, Hb; [ reflexivity |]. rewrite Hb. cbn. size.
Qed.

(** * Searching *)

(** Whether [t] is in [s] at the position [k]. *)
Definition occurs (t s : string) (k : nat) : Prop := exists l r, to_list s = l ++ to_list t ++ r /\ length l = k.

Lemma occurs_prefix t s k :
  occurs t s k <-> k <= length (to_list s) /\ is_prefix (to_list t) (skipn k (to_list s)) = true.
Proof.
  unfold occurs. rewrite is_prefix_spec. split.
  - intros (l & r & Hs & <-). rewrite Hs. split; [ rewrite length_app; size |]. exists r.
    now rewrite skipn_app, skipn_all, Nat.sub_diag.
  - intros [Hk [r Hr]]. exists (firstn k (to_list s)), r. pose proof (firstn_skipn k (to_list s)) as Hs. rewrite Hr in Hs.
    split; [ now symmetry |].
    rewrite length_firstn. size.
Qed.

(** [search] answers with the first place from [i] on, or the length. *)
Theorem search_spec t s i :
  nat_of i <= length (to_list s) ->
  let j := nat_of (search t s i) in
  nat_of i <= j <= length (to_list s) /\ (j < length (to_list s) -> occurs t s j) /\
  (forall k, nat_of i <= k < j -> ~ occurs t s k).
Proof.
  intros Hi j. subst j. unfold search. rewrite position_where_spec by exact Hi.
  set (p := is_prefix (to_list t)). pose proof (first_where_le p (skipn (nat_of i) (to_list s))) as Hle.
  rewrite length_skipn in Hle. unfold char63 in *. repeat split; [ size | size | |].
  - intros Hj. apply occurs_prefix. split; [ size |]. rewrite Nat.add_comm, <- skipn_skipn.
    apply (first_where_holds p). rewrite length_skipn. size.
  - intros k Hk [_ Hoccurs]%occurs_prefix.
    replace k with ((k - nat_of i) + nat_of i) in Hoccurs by size. rewrite <- skipn_skipn in Hoccurs.
    pose proof (first_where_before p (skipn (nat_of i) (to_list s)) (k - nat_of i) ltac:(size)) as Hno. apply Bool.not_true_iff_false in Hno. exact (Hno Hoccurs).
Qed.

Lemma occurs_length t s k : occurs t s k -> k + length (to_list t) <= length (to_list s).
Proof. intros (l & r & -> & <-). rewrite !length_app. size. Qed.

(** [find] answers with the first place, if there is one. *)
Theorem find_some t s i :
  find t s = Some i -> occurs t s (nat_of i) /\ forall k, k < nat_of i -> ~ occurs t s k.
Proof.
  unfold find. pose proof (search_spec t s 0 (Nat.le_0_l _)) as (Hle & Hat & Hbefore).
  set (j := search t s 0) in *. destruct (PrimInt63.leb _ _) eqn:Hfits; [| discriminate ]. intros [= <-].
  rewrite leb_nat in Hfits. apply Nat.leb_le in Hfits.
  pose proof (length_bound s). pose proof (length_bound t).
  rewrite nat_of_add, !nat_of_length in Hfits.
  2: { rewrite !to_Z_nat_of, nat_of_length. change Uint63.wB with 9223372036854775808%Z. size. }
  split; [| intros k Hk; apply Hbefore; change (nat_of 0) with 0; size ].
  destruct (Nat.eq_dec (nat_of j) (length (to_list s))) as [Heq | Hne]; [| apply Hat; size ].
  apply occurs_prefix. split; [ size |]. destruct (to_list t); [ reflexivity |]. cbn in Hfits. size.
Qed.
Theorem find_none t s : find t s = None -> forall k, ~ occurs t s k.
Proof.
  unfold find. pose proof (search_spec t s 0 (Nat.le_0_l _)) as (Hle & Hat & Hbefore).
  set (j := search t s 0) in *. destruct (PrimInt63.leb _ _) eqn:Hfits; [ discriminate |]. intros _ k Hk.
  rewrite leb_nat in Hfits. apply Nat.leb_gt in Hfits.
  pose proof (length_bound s). pose proof (length_bound t).
  rewrite nat_of_add, !nat_of_length in Hfits.
  2: { rewrite !to_Z_nat_of, nat_of_length. change Uint63.wB with 9223372036854775808%Z. size. }
  pose proof (occurs_length t s k Hk) as Hkt.
  destruct (Nat.lt_ge_cases k (nat_of j)) as [Hlt | Hge].
  - apply (Hbefore k); [ change (nat_of 0) with 0; size | exact Hk ].
  - assert (Hj : nat_of j < length (to_list s)) by (size).
    apply Hat, occurs_length in Hj. size.
Qed.
Theorem contains_spec t s : contains t s = true <-> exists k, occurs t s k.
Proof.
  unfold contains. destruct (find t s) as [i |] eqn:Hf; split; try discriminate.
  - intros _. exists (nat_of i). now apply find_some.
  - reflexivity.
  - intros [k Hk]. now apply (find_none t s Hf) in Hk.
Qed.

(** * Trimming *)

Definition is_space (b : int) : bool := is_in (to_list spaces) b.
(** Bytes that are all spaces. *)
Abbreviation blank := (Forall (fun b => is_space b = true)).

Lemma search_other_spaces s i :
  nat_of i <= length (to_list s) ->
  let a := nat_of (search_other spaces s i) in
  nat_of i <= a <= length (to_list s) /\ blank (slice (nat_of i) (a - nat_of i) (to_list s)) /\
  (a < length (to_list s) -> exists b r, skipn a (to_list s) = b :: r /\ is_space b = false).
Proof.
  intros Hi a. subst a. unfold search_other. rewrite position_where_spec by exact Hi. fold is_space.
  set (p := starts _). set (c := skipn (nat_of i) (to_list s)).
  pose proof (first_where_le p c) as Hle. assert (Hc : length c = length (to_list s) - nat_of i) by apply length_skipn.
  unfold char63 in *. repeat split; [ size | size | |].
  - unfold slice. fold c. replace (nat_of i + first_where p c - nat_of i) with (first_where p c) by size.
    clear. induction c as [| b c IH]; cbn [first_where firstn]; [ constructor |].
    destruct (p (b :: c)) eqn:Hp; [ constructor |]. constructor; [| exact IH ].
    unfold p in Hp. cbn in Hp. now apply Bool.negb_false_iff in Hp.
  - intros Ha. rewrite Nat.add_comm, <- skipn_skipn. fold c.
    assert (Hlt : first_where p c < length c) by size. pose proof (first_where_holds p c Hlt) as Hp.
    destruct (skipn (first_where p c) c) as [| b r]; [ discriminate Hp |]. exists b, r. split; [ reflexivity |].
    now apply Bool.negb_true_iff in Hp.
Qed.

Lemma end_of_other_spaces s :
  let e := nat_of (end_of_other spaces s) in
  e <= length (to_list s) /\ blank (skipn e (to_list s)) /\
  (e = 0 \/ exists l b, firstn e (to_list s) = l ++ [b] /\ is_space b = false).
Proof.
  intros e. subst e. unfold end_of_other. pose proof (kept_where_spec is_space (to_list s)) as Hk.
  change (is_in (to_list spaces)) with is_space.
  pose proof (length_bound s). rewrite nat_of_int_of; [ exact Hk |]. destruct Hk as [Hle _].
  change Uint63.wB with 9223372036854775808%Z. size.
Qed.

(** What does not start with a space, or does not end with one. *)
Definition starts_tight (c : bytes) : Prop := match c with b :: _ => is_space b = false | [] => True end.
Definition ends_tight (c : bytes) : Prop := c = [] \/ exists l b, c = l ++ [b] /\ is_space b = false.

(** Only spaces are taken from the ends, and all of them. *)
Theorem trim_spec s :
  exists l r, to_list s = l ++ to_list (trim s) ++ r /\ blank l /\ blank r /\
    starts_tight (to_list (trim s)) /\ ends_tight (to_list (trim s)).
Proof.
  pose proof (search_other_spaces s 0 (Nat.le_0_l _)) as (Ha & Hblank & Hfirst). change (nat_of 0) with 0 in *.
  pose proof (end_of_other_spaces s) as (He & Hrest & Hlast).
  unfold trim. set (a := search_other spaces s 0) in *. set (e := end_of_other spaces s) in *.
  rewrite Nat.sub_0_r in Hblank. unfold slice in Hblank. cbn [skipn] in Hblank.
  plain. destruct (Nat.eq_dec (nat_of a) (length (to_list s))) as [Hall | Hsome].
  - (* all are spaces *)
    assert (Hnone : to_list (between s a e) = []).
    { unfold between. rewrite sub_spec. change (to_nat a) with (nat_of a). rewrite Hall, skipn_all. apply firstn_nil. }
    rewrite Hnone, Hall, firstn_all in *. exists (to_list s), []. rewrite !app_nil_r. repeat split; auto. now left.
  - destruct Hfirst as (b & r & Hb & Hspace); [ size |].
    assert (Hin : In b (skipn (nat_of a) (to_list s))) by (plain; rewrite Hb; now left). plain.
    assert (Hae : nat_of a < nat_of e).
    { destruct (Nat.lt_ge_cases (nat_of a) (nat_of e)) as [| Hea]; [ assumption |]. exfalso.
      rewrite Forall_forall in Hrest. rewrite (Hrest b) in Hspace; [ discriminate |].
      replace (nat_of a) with ((nat_of a - nat_of e) + nat_of e) in Hin by size. rewrite <- skipn_skipn in Hin.
      rewrite <- (firstn_skipn (nat_of a - nat_of e)). apply in_or_app. now right. }
    rewrite to_list_between by size. unfold slice.
    exists (firstn (nat_of a) (to_list s)), (skipn (nat_of e) (to_list s)). repeat split; auto.
    + plain. replace (nat_of e) with ((nat_of e - nat_of a) + nat_of a) at 2 by size. rewrite <- skipn_skipn.
      now rewrite !firstn_skipn.
    + plain. rewrite Hb. replace (nat_of e - nat_of a) with (S (nat_of e - nat_of a - 1)) by size. exact Hspace.
    + destruct Hlast as [| (l & x & Hl & Hx)]; [ size |]. right.
      exists (skipn (nat_of a) l), x. split; [| exact Hx ]. plain.
      rewrite firstn_skipn_comm. replace (nat_of a + (nat_of e - nat_of a)) with (nat_of e) by size. rewrite Hl.
      assert (Hlen : length l = nat_of e - 1).
      { apply (f_equal (@length _)) in Hl. rewrite length_firstn, length_app in Hl. cbn in Hl. size. }
      rewrite skipn_app. replace (nat_of a - length l) with 0 by size. reflexivity.
Qed.

(** * Loops *)

(** Both branches of a test whose outcome the first is given. *)
Lemma tested {A} (b : bool) (P : A -> Prop) (f : b = true -> A) (g : b = false -> A) :
  (forall e, P (f e)) -> (forall e, P (g e)) ->
  P (match b as b' return b = b' -> A with true => f | false => g end eq_refl).
Proof. destruct b; auto. Qed.

(** What holds of a position if it does of those that a loop goes on from. *)
Lemma loop_ind s (P : int -> Prop) : (forall i, (forall j, ahead s j i -> P j) -> P i) -> forall i, P i.
Proof. exact (well_founded_ind (ahead_wf s) P). Qed.

(** ** [fold] *)

Theorem fold_spec {A} (f : A -> int -> A) s a : fold f s a = fold_left f (to_list s) a.
Proof.
  assert (Hfrom : forall i H a, fold_from f s a i H = fold_left f (skipn (nat_of i) (to_list s)) a).
  { intros i. induction i as [i IH] using (loop_ind s). intros [H] b. cbn [fold_from].
    refine (tested _ (fun r => r = _) _ _ _ _); intros Hi; plain.
    - pose proof (ahead_one s i Hi) as Hahead. rewrite IH by exact Hahead.
      assert (Hlt : nat_of i < length (to_list s)) by (destruct Hahead; rewrite nat_of_length in *; size). plain.
      assert (Hnext : nat_of (PrimInt63.add i 1) = S (nat_of i)).
      { rewrite nat_of_add; [ change (nat_of 1) with 1; size |]. rewrite (to_Z_nat_of i). pose proof (length_bound s).
        change (Uint63.to_Z 1) with 1%Z. change Uint63.wB with 9223372036854775808%Z. size. }
      rewrite Hnext, get_spec. change (to_nat i) with (nat_of i).
      assert (Hskip : forall (l : bytes) n, n < length l -> skipn n l = nth n l 0%uint63 :: skipn (S n) l).
      { clear. induction l as [| x l IHl]; intros [| n] Hn; cbn in *; try size; [ reflexivity |]. apply IHl. size. }
      plain. now rewrite (Hskip (to_list s) (nat_of i) Hlt).
    - rewrite skipn_all2; [ reflexivity |]. rewrite <- nat_of_length.
      assert (~ (Uint63.to_Z i < Uint63.to_Z (PrimString.length s))%Z) by (rewrite <- Uint63.ltb_spec; congruence).
      rewrite !to_Z_nat_of in *. size. }
  unfold fold. now rewrite Hfrom.
Qed.

Lemma to_list_pushes (g : int -> int) : (forall b, char63_valid b -> char63_valid (g b)) ->
  forall c t, Forall char63_valid c -> (Z.of_nat (length (to_list t) + length c) <= 16777211)%Z ->
  to_list (fold_left (fun t b => push t (g b)) c t) = to_list t ++ map g c.
Proof.
  intros Hg c. induction c as [| b c IH]; intros t Hc Hlen; cbn [fold_left map]; [ now rewrite app_nil_r |].
  inversion Hc as [| ? ? Hb Hc']; subst. cbn [length] in Hlen.
  assert (Hpush : to_list (push t (g b)) = to_list t ++ [g b]) by (rewrite to_list_push by size; now rewrite (Hg b Hb)).
  rewrite IH, Hpush; [ now rewrite <- app_assoc | exact Hc' |]. rewrite Hpush, length_app. cbn. size.
Qed.

Lemma valid_range b : char63_valid b <-> (Uint63.to_Z b < 256)%Z.
Proof.
  unfold char63_valid. split.
  - intros <-. rewrite Uint63.land_spec'. change (Uint63.to_Z 255) with (Z.ones 8). rewrite Z.land_ones by size.
    apply Z.mod_pos_bound. size.
  - intros Hb. pose proof (Uint63.to_Z_bounded b). apply Uint63.to_Z_inj. rewrite Uint63.land_spec'.
    change (Uint63.to_Z 255) with (Z.ones 8). rewrite Z.land_ones by size. apply Z.mod_small. size.
Qed.

(** Each byte is changed by itself. *)
Theorem to_list_lower s : to_list (lower s) = map lower_byte (to_list s).
Proof.
  unfold lower. rewrite fold_spec, (to_list_pushes lower_byte); [ reflexivity | | apply to_list_valid | exact (length_bound s) ].
  intros b Hb. unfold lower_byte. destruct (PrimInt63.leb 65 b) eqn:H1; [| exact Hb ].
  destruct (PrimInt63.leb b 90) eqn:H2; [| exact Hb ]. cbn [andb]. apply Uint63.leb_spec in H2.
  change (Uint63.to_Z 90) with 90%Z in H2. pose proof (Uint63.to_Z_bounded b). apply valid_range.
  rewrite Uint63.add_spec. change (Uint63.to_Z 32) with 32%Z.
  rewrite Z.mod_small by (change Uint63.wB with 9223372036854775808%Z; size). size.
Qed.
Theorem to_list_upper s : to_list (upper s) = map upper_byte (to_list s).
Proof.
  unfold upper. rewrite fold_spec, (to_list_pushes upper_byte); [ reflexivity | | apply to_list_valid | exact (length_bound s) ].
  intros b Hb. unfold upper_byte. destruct (PrimInt63.leb 97 b) eqn:H1; [| exact Hb ].
  destruct (PrimInt63.leb b 122) eqn:H2; [| exact Hb ]. cbn [andb]. apply Uint63.leb_spec in H1, H2.
  change (Uint63.to_Z 97) with 97%Z in H1. change (Uint63.to_Z 122) with 122%Z in H2. apply valid_range.
  rewrite Uint63.sub_spec. change (Uint63.to_Z 32) with 32%Z.
  rewrite Z.mod_small by (change Uint63.wB with 9223372036854775808%Z; size). size.
Qed.

(** ** Splitting and joining *)

(** [l] with [sep] between them. *)
Fixpoint joined (sep : bytes) (l : list bytes) : bytes :=
  match l with
  | [] => []
  | [c] => c
  | c :: l => c ++ sep ++ joined sep l
  end.

Lemma joined_cons sep c l : l <> [] -> joined sep (c :: l) = c ++ sep ++ joined sep l.
Proof. now destruct l. Qed.

(** [join], as long as the result is a string's length. *)
Theorem to_list_join sep l :
  (Z.of_nat (length (joined (to_list sep) (map to_list l))) <= 16777211)%Z ->
  to_list (join sep l) = joined (to_list sep) (map to_list l).
Proof.
  destruct l as [| s l]; [ reflexivity |]. cbn [join]. revert s.
  induction l as [| t l IH]; intros s Hlen; [ reflexivity |]. cbn [join_onto].
  assert (Hjoined : joined (to_list sep) (map to_list (s :: t :: l)) =
      joined (to_list sep) ((to_list s ++ to_list sep ++ to_list t) :: map to_list l)).
  { destruct l; cbn; [ reflexivity |]. now rewrite <- !app_assoc. }
  assert (Hst : to_list (append (append s sep) t) = to_list s ++ to_list sep ++ to_list t).
  { rewrite Hjoined in Hlen. assert (Hle : (Z.of_nat (length (to_list s ++ to_list sep ++ to_list t)) <= 16777211)%Z).
    { destruct (map to_list l); cbn [joined] in Hlen; [ exact Hlen |]. rewrite length_app in Hlen. size. }
    rewrite !length_app in Hle. rewrite !to_list_append; rewrite ?to_list_append, ?length_app; try (size).
    now rewrite <- app_assoc. }
  rewrite IH.
  - rewrite Hjoined. cbn [map]. now rewrite Hst.
  - cbn [map]. rewrite Hst, <- Hjoined. exact Hlen.
Qed.

Lemma split_from_nonempty sep s Hsep i H : split_from sep s Hsep i H <> [].
Proof. destruct H as [H]. cbn [split_from]. now apply (tested _ (fun r => r <> [])). Qed.

Lemma search_more sep s i :
  is_empty sep = false -> PrimInt63.ltb (search sep s i) (PrimString.length s) = true ->
  let j := nat_of (search sep s i) in
  nat_of i <= j < length (to_list s) /\ occurs sep s j /\ (forall k, nat_of i <= k < j -> ~ occurs sep s k) /\
  nat_of (PrimInt63.add (search sep s i) (PrimString.length sep)) = j + length (to_list sep) /\
  ahead s (PrimInt63.add (search sep s i) (PrimString.length sep)) i.
Proof.
  intros Hsep Hmore j. pose proof (separator_ahead sep s i _ Hsep eq_refl Hmore) as Hahead.
  pose proof (position_where_found s _ i _ eq_refl Hmore) as Hj. fold (search sep s i) in Hj. fold j in Hj.
  pose proof (search_spec sep s i) as Hs. cbn zeta in Hs. fold j in Hs. destruct Hs as (_ & Hat & Hbefore); [ size |].
  split; [ exact Hj |]. split; [ now apply Hat |]. split; [ exact Hbefore |]. split; [| exact Hahead ].
  unfold j. rewrite nat_of_add, nat_of_length; [ reflexivity |]. pose proof (length_bound s). pose proof (length_bound sep).
  rewrite !to_Z_nat_of, nat_of_length. fold j. change Uint63.wB with 9223372036854775808%Z. size.
Qed.

(** What was split can be joined again. *)
Theorem join_split sep s : join sep (split sep s) = s.
Proof.
  apply to_list_inj. unfold split. refine (tested _ (fun r => to_list (join sep r) = _) _ _ _ _); [ reflexivity |].
  intros Hsep.
  assert (Hfrom : forall i H, nat_of i <= length (to_list s) ->
      joined (to_list sep) (map to_list (split_from sep s Hsep i H)) = skipn (nat_of i) (to_list s)).
  { intros i. induction i as [i IH] using (loop_ind s). intros [H] Hi. cbn [split_from].
    refine (tested _ (fun r => joined _ (map to_list r) = _) _ _ _ _); intros Hmore; plain.
    - destruct (search_more sep s i Hsep Hmore) as (Hj & Hoccurs & _ & Hnext & Hahead).
      cbn [map]. rewrite joined_cons by (intros Hnil%map_eq_nil; now apply split_from_nonempty in Hnil).
      pose proof (occurs_length _ _ _ Hoccurs) as Hfits.
      rewrite IH; [| exact Hahead | rewrite Hnext; size ].
      rewrite to_list_between by size. rewrite Hnext. set (j := nat_of (search sep s i)) in *.
      destruct Hoccurs as (l & r & Hs & Hl).
      assert (Hrest : skipn j (to_list s) = to_list sep ++ skipn (j + length (to_list sep)) (to_list s)).
      { rewrite (Nat.add_comm j), <- skipn_skipn, Hs, <- Hl, skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
        now rewrite skipn_app, skipn_all, Nat.sub_diag. }
      rewrite (cut (nat_of i) j) by size. f_equal. now symmetry.
    - cbn. apply to_list_from. }
  rewrite to_list_join; rewrite Hfrom by apply Nat.le_0_l; [ reflexivity | exact (length_bound s) ].
Qed.

(** And no part has a separator in it. *)
Theorem split_parts sep s : is_empty sep = false -> Forall (fun t => contains sep t = false) (split sep s).
Proof.
  intros Hne. unfold split. refine (tested _ (fun r => Forall _ r) _ _ _ _); [ congruence |]. intros Hsep. clear Hne.
  assert (Hpart : forall t l r n, to_list s = l ++ to_list t ++ r -> length l = n ->
      (forall k, n <= k < n + length (to_list t) -> ~ occurs sep s k) -> contains sep t = false).
  { intros t l r n Hs Hn Hnone. destruct (contains sep t) eqn:Hc; [| reflexivity ]. exfalso.
    apply contains_spec in Hc. destruct Hc as [k Hk]. pose proof (occurs_length _ _ _ Hk) as Hfits.
    assert (Hpos : 0 < length (to_list sep)).
    { destruct (to_list sep) eqn:Hl; [| cbn; size ]. exfalso.
      assert (Hnil : sep = ""%pstring) by (apply to_list_inj; exact Hl). apply is_empty_spec in Hnil. congruence. }
    apply (Hnone (n + k)); [ size |]. destruct Hk as (l' & r' & Ht & Hk).
    exists (l ++ l'), (r' ++ r). split; [ rewrite Hs, Ht, <- !app_assoc; reflexivity | rewrite length_app; size ]. }
  assert (Hfrom : forall i H, nat_of i <= length (to_list s) ->
      Forall (fun t => contains sep t = false) (split_from sep s Hsep i H)).
  { intros i. induction i as [i IH] using (loop_ind s). intros [H] Hi. cbn [split_from].
    refine (tested _ (fun r => Forall _ r) _ _ _ _); intros Hmore; plain.
    - destruct (search_more sep s i Hsep Hmore) as (Hj & Hoccurs & Hbefore & Hnext & Hahead).
      pose proof (occurs_length _ _ _ Hoccurs) as Hfits.
      constructor; [| apply IH; [ exact Hahead | rewrite Hnext; size ]].
      set (j := nat_of (search sep s i)) in *.
      apply (Hpart _ (firstn (nat_of i) (to_list s)) (skipn j (to_list s)) (nat_of i)).
      + rewrite to_list_between by (fold j; size). fold j. plain. rewrite <- (cut (nat_of i) j) by size.
        symmetry. apply firstn_skipn.
      + rewrite length_firstn. size.
      + intros k Hk. apply Hbefore. rewrite to_list_between in Hk by (fold j; size). fold j in Hk.
        rewrite length_slice in Hk. size.
    - constructor; [| constructor ].
      apply (Hpart _ (firstn (nat_of i) (to_list s)) [] (nat_of i)).
      + now rewrite to_list_from, app_nil_r, firstn_skipn.
      + rewrite length_firstn. size.
      + pose proof (search_spec sep s i Hi) as (Hj & _ & Hbefore). intros k Hk. apply Hbefore.
        rewrite to_list_from, length_skipn in Hk.
        assert (~ (Uint63.to_Z (search sep s i) < Uint63.to_Z (PrimString.length s))%Z) by (rewrite <- Uint63.ltb_spec; congruence).
        rewrite !to_Z_nat_of, nat_of_length in *. size. }
  apply Hfrom, Nat.le_0_l.
Qed.

(** What is before the first separator, and after it. *)
Theorem split_first_spec sep s a b :
  split_first sep s = Some (a, b) ->
  to_list s = to_list a ++ to_list sep ++ to_list b /\ forall k, k < length (to_list a) -> ~ occurs sep s k.
Proof.
  unfold split_first. destruct (find sep s) as [i |] eqn:Hf; [| discriminate ]. intros [= <- <-].
  destruct (find_some sep s i Hf) as [Hat Hbefore]. pose proof (occurs_length _ _ _ Hat) as Hfits.
  pose proof (length_bound s). pose proof (length_bound sep).
  assert (Hnext : nat_of (PrimInt63.add i (PrimString.length sep)) = nat_of i + length (to_list sep)).
  { rewrite nat_of_add, nat_of_length; [ reflexivity |]. rewrite !to_Z_nat_of, nat_of_length.
    change Uint63.wB with 9223372036854775808%Z. size. }
  assert (Ha : to_list (between s 0 i) = firstn (nat_of i) (to_list s)).
  { rewrite to_list_between by apply Nat.le_0_l. unfold slice. now rewrite Nat.sub_0_r. }
  rewrite Ha, to_list_from, Hnext. split.
  - destruct Hat as (l & r & Hs & Hl). rewrite Hs, <- Hl.
    rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r. do 2 f_equal.
    rewrite (Nat.add_comm (length l)), <- skipn_skipn, skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
    now rewrite skipn_app, skipn_all, Nat.sub_diag.
  - intros k Hk. apply Hbefore. rewrite length_firstn in Hk. size.
Qed.
Theorem split_first_none sep s : split_first sep s = None -> forall k, ~ occurs sep s k.
Proof. unfold split_first. destruct (find sep s) eqn:Hf; [ discriminate | intros _; now apply find_none ]. Qed.

(** ** Words *)
(** The words have all that is not a space, in order; none is empty or has a
    space in it. *)
Theorem words_spec s :
  flat_map to_list (words s) = filter (fun b => negb (is_space b)) (to_list s) /\
  Forall (fun w => to_list w <> [] /\ Forall (fun b => is_space b = false) (to_list w)) (words s).
Proof.
  assert (Hfrom : forall i H, nat_of i <= length (to_list s) ->
      flat_map to_list (words_from s i H) = filter (fun b => negb (is_space b)) (skipn (nat_of i) (to_list s)) /\
      Forall (fun w => to_list w <> [] /\ Forall (fun b => is_space b = false) (to_list w)) (words_from s i H)).
  { intros i. induction i as [i IH] using (loop_ind s). intros [H] Hi. cbn [words_from].
    pose proof (search_other_spaces s i Hi) as (Ha & Hblank & Hfirst). set (a := search_other spaces s i) in *.
    assert (Hnone : forall c, blank c -> filter (fun b => negb (is_space b)) c = []).
    { induction 1 as [| b c Hb _ IHc]; cbn; [ reflexivity |]. now rewrite Hb. }

    refine (tested _ (fun r => _ r = _ /\ Forall _ r) _ _ _ _); intros Hmore; plain.
    - set (b := search_any spaces s a).
      pose proof (word_ahead s i a b eq_refl Hmore eq_refl) as Hahead.
      assert (Hlt : nat_of a < length (to_list s)) by (apply (position_where_found s _ i a eq_refl Hmore)).
      set (p := starts is_space).
      assert (Hb : nat_of b = nat_of a + first_where p (skipn (nat_of a) (to_list s))).
      { unfold b, search_any. now rewrite position_where_spec by size. }
      pose proof (first_where_le p (skipn (nat_of a) (to_list s))) as Hle. rewrite length_skipn in Hle.
      assert (Hble : nat_of b <= length (to_list s)) by size. pose proof (fun H' => IH b Hahead H' Hble) as Hrest.
      assert (Hword : Forall (fun x => is_space x = false) (to_list (between s a b))).
      { rewrite to_list_between by size. unfold slice. rewrite Hb. replace (_ + _ - _) with (first_where p (skipn (nat_of a) (to_list s))) by size.
        plain. match goal with |- context [first_where p ?c] => generalize c end. clear. induction l as [| x l IHl]; cbn [first_where firstn]; [ constructor |].
        destruct (p (x :: l)) eqn:Hp; constructor; [ exact Hp | exact IHl ]. }
      split.
      + cbn [flat_map]. rewrite (proj1 (Hrest _)), (cut (nat_of i) (nat_of a)), (cut (nat_of a) (nat_of b)) by size.
        rewrite !filter_app, (Hnone _ Hblank), <- to_list_between by size. cbn [app]. f_equal.
        symmetry. apply forallb_filter_id, forallb_forall. intros x Hx. rewrite Forall_forall in Hword. now rewrite (Hword x Hx).
      + constructor; [| apply (proj2 (Hrest _)) ]. split; [| exact Hword ]. rewrite to_list_between by size. unfold slice.
        destruct (Hfirst Hlt) as (x & r & Hx & Hspace). plain. rewrite Hx in Hb.
        assert (Hp : first_where p (x :: r) = S (first_where p r)) by (cbn; unfold p at 1; cbn; now rewrite Hspace).
        rewrite Hx, Hb, Hp. replace (nat_of a + S (first_where p r) - nat_of a) with (S (first_where p r)) by size. discriminate.
    - split; [| constructor ]. cbn [flat_map].
      assert (Hend : nat_of a = length (to_list s)).
      { assert (~ (Uint63.to_Z a < Uint63.to_Z (PrimString.length s))%Z) by (rewrite <- Uint63.ltb_spec; congruence).
        rewrite !to_Z_nat_of, nat_of_length in *. size. }
      now rewrite (cut (nat_of i) (nat_of a)), Hend, skipn_all, app_nil_r, <- Hend, (Hnone _ Hblank) by size. }
  apply Hfrom, Nat.le_0_l.
Qed.

(** ** Numbers *)

(** The value of the digits [c] after [n]. *)
Definition value (n : Z) (c : bytes) : Z := fold_left (fun n b => (n * 10 + (Uint63.to_Z b - 48))%Z) c n.
Definition digit (b : int) : Prop := (48 <= Uint63.to_Z b <= 57)%Z.

Lemma value_app n c c' : value n (c ++ c') = value (value n c) c'.
Proof. apply fold_left_app. Qed.
Lemma value_ge c : forall n, Forall digit c -> (0 <= n)%Z -> (n <= value n c)%Z.
Proof.
  induction c as [| b c IH]; intros n Hc Hn; [ apply Z.le_refl |]. inversion Hc as [| ? ? Hb Hc']; subst. unfold digit in Hb.
  cbn. specialize (IH (n * 10 + (Uint63.to_Z b - 48))%Z Hc'). unfold value in IH. size.
Qed.

Lemma add_digit_spec n b :
  digit b -> add_digit (Some n) b =
    if (Uint63.to_Z n * 10 + (Uint63.to_Z b - 48) <? Uint63.wB)%Z
    then Some (Uint63.of_Z (Uint63.to_Z n * 10 + (Uint63.to_Z b - 48))) else None.
Proof.
  intros Hb. unfold digit in Hb. unfold add_digit. change Uint63.wB with 9223372036854775808%Z in *.
  rewrite (proj2 (Uint63.leb_spec 48 b)), (proj2 (Uint63.leb_spec b 57)) by (change (Uint63.to_Z 48) with 48%Z; change (Uint63.to_Z 57) with 57%Z; size).
  cbn [andb]. set (d := PrimInt63.sub b 48).
  assert (Hd : Uint63.to_Z d = (Uint63.to_Z b - 48)%Z).
  { unfold d. rewrite Uint63.sub_spec. change (Uint63.to_Z 48) with 48%Z. apply Z.mod_small. change Uint63.wB with 9223372036854775808%Z. size. }
  pose proof (Uint63.to_Z_bounded n) as Hn. rewrite <- Hd.
  set (cap := 922337203685477580%uint63). assert (Hcap : Uint63.to_Z cap = 922337203685477580%Z) by reflexivity.
  assert (Htest : (PrimInt63.ltb n cap || (PrimInt63.eqb n cap && PrimInt63.leb d 7))%bool
                  = (Uint63.to_Z n * 10 + Uint63.to_Z d <? 9223372036854775808)%Z).
  { apply Bool.eq_true_iff_eq. rewrite Bool.orb_true_iff, Bool.andb_true_iff, Uint63.ltb_spec, Uint63.eqb_spec, Uint63.leb_spec, Z.ltb_lt.
    change (Uint63.to_Z 7) with 7%Z. rewrite Hcap. split.
    - intros [? | [-> ?]]; [ size |]. rewrite Hcap. size.
    - intros Hlt. destruct (Z.eq_dec (Uint63.to_Z n) (Uint63.to_Z cap)) as [Heq |]; [| left; size ].
      right. split; [ now apply Uint63.to_Z_inj | size ]. }
  rewrite Htest. destruct (Z.ltb_spec (Uint63.to_Z n * 10 + Uint63.to_Z d) 9223372036854775808) as [Hlt |]; [| reflexivity ].
  f_equal. apply Uint63.to_Z_inj. rewrite Uint63.of_Z_spec, Uint63.add_spec, Uint63.mul_spec. change (Uint63.to_Z 10) with 10%Z.
  change Uint63.wB with 9223372036854775808%Z in *. rewrite (Z.mod_small (_ * _)) by size. reflexivity.
Qed.

Lemma add_digit_none c : fold_left add_digit c None = None.
Proof. induction c; auto. Qed.

(** [to_int] of digits is their value, if that is an [int]. *)
Theorem to_int_digits s :
  s <> ""%pstring -> Forall digit (to_list s) ->
  to_int s = if (value 0 (to_list s) <? Uint63.wB)%Z then Some (Uint63.of_Z (value 0 (to_list s))) else None.
Proof.
  intros Hs Hdigits. unfold to_int. destruct (is_empty s) eqn:He; [ now apply is_empty_spec in He |].
  rewrite fold_spec. change 0%Z with (Uint63.to_Z 0). generalize 0%uint63 as n. revert Hdigits. generalize (to_list s).
  induction l as [| b c IH]; intros Hc n.
  - change (value (Uint63.to_Z n) []) with (Uint63.to_Z n). cbn [fold_left]. pose proof (Uint63.to_Z_bounded n) as Hn. destruct (Z.ltb_spec (Uint63.to_Z n) Uint63.wB); [| size ]. now rewrite Uint63.of_to_Z.
  - inversion Hc as [| ? ? Hb Hc']; subst. cbn [fold_left]. rewrite add_digit_spec by exact Hb.
    set (m := (Uint63.to_Z n * 10 + (Uint63.to_Z b - 48))%Z). pose proof (Uint63.to_Z_bounded n) as Hn.
    assert (Hm : (0 <= m)%Z) by (unfold digit in Hb; size).
    change (value (Uint63.to_Z n) (b :: c)) with (value m c). destruct (Z.ltb_spec m Uint63.wB) as [Hlt | Hge].
    + rewrite IH by exact Hc'. now rewrite Uint63.of_Z_spec, Z.mod_small by size.
    + pose proof (value_ge c m Hc' Hm). rewrite add_digit_none. destruct (Z.ltb_spec (value m c) Uint63.wB); [ size | reflexivity ].
Qed.

(** Anything else is no number. *)
Theorem to_int_other s : ~ Forall digit (to_list s) -> to_int s = None.
Proof.
  intros Hs. unfold to_int. destruct (is_empty s); [ reflexivity |]. rewrite fold_spec. generalize (Some 0%uint63).
  revert Hs. generalize (to_list s). induction l as [| b c IH]; intros Hc o; [ now destruct Hc |]. cbn [fold_left].
  destruct o as [n |]; [| apply add_digit_none ].
  destruct (PrimInt63.leb 48 b && PrimInt63.leb b 57)%bool eqn:Hb.
  - apply IH. intros Hc'. apply Hc. constructor; [| exact Hc' ]. apply Bool.andb_true_iff in Hb.
    now rewrite !Uint63.leb_spec in Hb.
  - unfold add_digit at 2. rewrite Hb. apply add_digit_none.
Qed.

Lemma decimal_spec fuel : forall n, (Uint63.to_Z n < 10 ^ Z.of_nat fuel)%Z -> fuel <> 0 ->
  value 0 (decimal fuel n) = Uint63.to_Z n /\ Forall digit (decimal fuel n) /\ decimal fuel n <> [] /\
  length (decimal fuel n) <= fuel.
Proof.
  induction fuel as [| fuel IH]; intros n Hn Hfuel; [ congruence |]. cbn [decimal].
  pose proof (Uint63.to_Z_bounded n) as Hb. pose proof (Z.mod_pos_bound (Uint63.to_Z n) 10 ltac:(size)) as Hmod.
  assert (Hd : Uint63.to_Z (PrimInt63.add 48 (PrimInt63.mod n 10)) = (48 + Uint63.to_Z n mod 10)%Z).
  { rewrite Uint63.add_spec, Uint63.mod_spec. change (Uint63.to_Z 48) with 48%Z. change (Uint63.to_Z 10) with 10%Z.
    apply Z.mod_small. change Uint63.wB with 9223372036854775808%Z. size. }
  assert (Hdigit : digit (PrimInt63.add 48 (PrimInt63.mod n 10))) by (unfold digit; size).
  destruct (PrimInt63.ltb n 10) eqn:Hlt.
  - apply Uint63.ltb_spec in Hlt. change (Uint63.to_Z 10) with 10%Z in Hlt. cbn [app length]. repeat split; auto; [| discriminate | size ].
    unfold value. cbn [fold_left]. rewrite Hd, Z.mod_small by size. size.
  - assert (Hge : (10 <= Uint63.to_Z n)%Z).
    { apply Z.nlt_ge. change 10%Z with (Uint63.to_Z 10). rewrite <- Uint63.ltb_spec. congruence. }
    assert (Hdiv : Uint63.to_Z (PrimInt63.div n 10) = (Uint63.to_Z n / 10)%Z) by apply Uint63.div_spec.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hn by size.
    destruct (IH (PrimInt63.div n 10)) as (Hv & Hall & _ & Hlen).
    { rewrite Hdiv. apply Z.div_lt_upper_bound; size. }
    { intros ->. change (10 ^ Z.of_nat 0)%Z with 1%Z in Hn. size. }
    repeat split.
    + rewrite value_app, Hv, Hdiv. unfold value. cbn [fold_left]. rewrite Hd. pose proof (Z.div_mod (Uint63.to_Z n) 10). size.
    + apply Forall_app. split; [ exact Hall | now constructor ].
    + intros Hnil%app_eq_nil. now destruct Hnil.
    + rewrite length_app. cbn. size.
Qed.

(** What was written is read back. *)
Theorem to_int_of_int n : to_int (of_int n) = Some n.
Proof.
  pose proof (Uint63.to_Z_bounded n) as Hb. change Uint63.wB with 9223372036854775808%Z in Hb.
  destruct (decimal_spec 19 n) as (Hv & Hall & Hne & Hlen); [ change (10 ^ Z.of_nat 19)%Z with 10000000000000000000%Z; size | discriminate |].
  assert (Hto : to_list (of_int n) = decimal 19 n).
  { apply to_of_list.
    - eapply Forall_impl; [| exact Hall ]. intros b Hd. apply valid_range. unfold digit in Hd. size.
    - change (Uint63.to_Z PrimString.max_length) with 16777211%Z. size. }
  rewrite to_int_digits, Hto, Hv.
  - destruct (Z.ltb_spec (Uint63.to_Z n) Uint63.wB) as [_ |]; [ now rewrite Uint63.of_to_Z | change Uint63.wB with 9223372036854775808%Z in *; size ].
  - intros Hs. rewrite Hs in Hto. symmetry in Hto. contradiction.
  - now rewrite Hto.
Qed.
