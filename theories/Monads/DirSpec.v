(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Total-correctness specifications for programs on folders and temporary
   files, in the model of [DirModel.v].  [Spec.v] has [spec] and the rules
   every program shares, and [FileSpec.v] those for files.

   [locate_entry] is what paths need: a name after a slash leads into the
   folder that the path before it leads to.

   Not extracted.
*)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString Lia Permutation.
From Crane Require Import Monads.ITree Monads.IODefs Monads.DirDefs Monads.PathDefs Monads.TempFileDefs Monads.DirModel.
Import ListNotations.
Local Abbreviation length := List.length.
#[local] Arguments Uint63.to_Z : simpl never.
#[local] Arguments Uint63.of_Z : simpl never.
#[local] Arguments nat_of : simpl never.
#[local] Arguments int_of : simpl never.

(** * Locations *)

Lemma same_path_spec p : forall q, same_path p q = true <-> p = q.
Proof.
  induction p as [| a p IH]; intros [| b q]; cbn; try (split; [ discriminate | discriminate ]); [ tauto |].
  rewrite Bool.andb_true_iff, same_bytes_spec, IH. split; [ intros [-> ->]; reflexivity | intros [= -> ->]; auto ].
Qed.
Lemma same_path_refl p : same_path p p = true.
Proof. now apply same_path_spec. Qed.

Lemma within_spec p q : within p q = true <-> exists l, q = l ++ p.
Proof.
  induction q as [| n q IH]; cbn; rewrite Bool.orb_true_iff, same_path_spec.
  - split.
    + intros [-> | [=]]. now exists [].
    + intros ([| ? ?] & [=]). now left.
  - rewrite IH. split.
    + intros [-> | (l & ->)]; [ now exists [] | now exists (n :: l) ].
    + intros ([| m l] & Hq); [ now left | right ]. injection Hq as -> ->. now exists l.
Qed.

Lemma folder_in_spec t p : folder_in t p = true <-> p = [] \/ In p (folders t).
Proof.
  unfold folder_in. destruct p as [| n p]; [ tauto |]. rewrite existsb_exists. split.
  - intros (q & Hq & Heq). apply same_path_spec in Heq. subst q. now right.
  - intros [[=] | Hp]. exists (n :: p). split; [ exact Hp | apply same_path_refl ].
Qed.

Lemma lookup_name_in p l i : lookup_name p l = Some i -> In (p, i) l.
Proof.
  induction l as [| [q j] l IH]; cbn; [ discriminate |]. destruct (same_path p q) eqn:Hq.
  - apply same_path_spec in Hq. intros [= ->]. subst q. now left.
  - intros Hl. right. now apply IH.
Qed.

(** What is there is named in the folder it is in. *)
Lemma children_there w n p : is_there w (n :: p) = true -> In n (children w p).
Proof.
  unfold is_there. rewrite Bool.orb_true_iff. intros Hthere. unfold children. apply in_flat_map. exists (n :: p). split.
  - apply in_or_app. destruct Hthere as [Hf | Hf].
    + left. change (folder_in (place w) (n :: p) = true) in Hf. apply folder_in_spec in Hf. destruct Hf as [[=] | Hf]. exact Hf.
    + right. destruct (lookup_name (n :: p) (names w)) as [i |] eqn:Hl; [| discriminate ].
      apply lookup_name_in in Hl. now apply (in_map fst) in Hl.
  - cbn. rewrite same_path_refl. now left.
Qed.

(** Every file and folder is in a folder. *)
Definition rooted (w : world) : Prop := forall n p, is_there w (n :: p) = true -> is_folder w p = true.

Lemma rooted_within w p q : rooted w -> within p q = true -> is_there w q = true -> is_there w p = true.
Proof.
  intros Hw (l & ->)%within_spec. induction l as [| n l IH]; cbn; [ auto |]. intros Hthere. apply IH.
  unfold is_there. now rewrite (Hw _ _ Hthere).
Qed.

(** * Written paths *)

Lemma walk_app t l1 l2 : forall here,
  walk t here (l1 ++ l2) = match walk t here l1 with Some p => walk t p l2 | None => None end.
Proof. induction l1 as [| n l1 IH]; intros here; cbn; [ reflexivity |]. destruct (folder_in t here); [ apply IH | reflexivity ]. Qed.

Lemma split_path_nonempty c : split_path c <> [].
Proof. destruct c as [| b c]; cbn; [ discriminate |]. destruct (PrimInt63.eqb b 47); [ discriminate |]. destruct (split_path c); discriminate. Qed.

Lemma split_path_app a c : split_path (a ++ 47%uint63 :: c) = split_path a ++ split_path c.
Proof.
  induction a as [| b a IH]; cbn; [ reflexivity |]. rewrite IH.
  destruct (PrimInt63.eqb b 47); [ reflexivity |].
  destruct (split_path a) eqn:Ha; [| reflexivity ]. now apply split_path_nonempty in Ha.
Qed.

Lemma split_path_name n : ~ In 47%uint63 n -> split_path n = [n].
Proof.
  induction n as [| b n IH]; intros Hn; cbn; [ reflexivity |].
  replace (PrimInt63.eqb b 47) with false.
  - rewrite IH; [ reflexivity | intros Hin; apply Hn; now right ].
  - symmetry. apply Uint63.eqb_false_spec. intros ->. apply Hn. now left.
Qed.

Lemma split_path_clean c n : In n (split_path c) -> ~ In 47%uint63 n.
Proof.
  revert n. induction c as [| b c IH]; cbn; intros n; [ intros [<- | []] []|].
  destruct (PrimInt63.eqb b 47) eqn:Hb.
  - intros [<- | Hn]; [ intros [] | now apply IH ].
  - destruct (split_path c) as [| m l] eqn:Hc; intros [<- | Hn].
    + intros [-> | []]. now rewrite Uint63.eqb_refl in Hb.
    + destruct Hn.
    + intros [-> | Hin]; [ now rewrite Uint63.eqb_refl in Hb |]. exact (IH m (or_introl eq_refl) Hin).
    + apply IH. now right.
Qed.

Lemma split_path_entry c n : ~ In 47%uint63 n -> exists l, split_path (entry c n) = l ++ [n].
Proof.
  intros Hn%split_path_name. unfold entry. destruct c as [| b c0]; [ now exists [] |]. set (c := b :: c0).
  destruct (PrimInt63.eqb (last c 0) 47)%uint63 eqn:Hl.
  - apply Uint63.eqb_spec in Hl. destruct (exists_last (l := c) ltac:(discriminate)) as (a & x & Ha).
    rewrite Ha, last_last in Hl. subst x. exists (split_path a). now rewrite Ha, <- app_assoc, <- Hn, <- split_path_app.
  - exists (split_path c). now rewrite <- Hn, <- split_path_app.
Qed.

(** What ends with a name does not end with a slash. *)
Lemma ends_with_name_last s : ends_with_name s = true -> PrimInt63.eqb (last (to_list s) 0%uint63) 47 = false.
Proof.
  unfold ends_with_name. intros Hs. destruct (PrimInt63.eqb _ 47) eqn:Hl; [| reflexivity ].
  apply Uint63.eqb_spec in Hl. destruct (to_list s) as [| b c0]; [ discriminate |]. set (c := b :: c0) in *.
  destruct (exists_last (l := c) ltac:(discriminate)) as (a & x & Ha). rewrite Ha, last_last in Hl. subst x.
  rewrite Ha, split_path_app in Hs. cbn [split_path] in Hs. now rewrite last_last in Hs.
Qed.

(** Where [c] leads, as [locate_in] has it for a string. *)
Definition leads (t : tree) (c : bytes) (p : location) : Prop := c <> [] /\ walk t (start_of t c) (split_path c) = Some p.

Lemma locate_leads w s p : locate w s = Some p <-> leads (place w) (to_list s) p.
Proof. unfold locate, locate_in, leads. destruct (to_list s); [ intuition congruence |]. intuition congruence. Qed.

Lemma leads_entry t c p n :
  leads t c p -> folder_in t p = true -> ~ In 47%uint63 n -> step_of n = Into n -> leads t (entry c n) (n :: p).
Proof.
  intros (Hc & Hwalk) Hp Hslash Hstep.
  assert (Hlast : walk t p (split_path n) = Some (n :: p))
    by (rewrite split_path_name by exact Hslash; cbn; now rewrite Hp, Hstep).
  assert (Hstart : forall c', start_of t (c ++ c') = start_of t c) by (intros; now destruct c).
  unfold entry. destruct c as [| b c0]; [ congruence |]. set (c := b :: c0) in *.
  destruct (PrimInt63.eqb (last c 0) 47)%uint63 eqn:Hl.
  - apply Uint63.eqb_spec in Hl. destruct (exists_last Hc) as (a & x & Ha). rewrite Ha, last_last in Hl. subst x.
    split; [ rewrite Ha; now destruct a |]. rewrite Hstart. revert Hwalk. rewrite Ha at 2 4.
    rewrite <- app_assoc. cbn [app]. rewrite !split_path_app, !walk_app.
    destruct (walk t (start_of t c) (split_path a)) as [q |]; [| discriminate ]. cbn [split_path walk step_of].
    destruct (folder_in t q); [| discriminate ]. intros [= ->]. exact Hlast.
  - split; [ now destruct c |]. rewrite Hstart, split_path_app, walk_app, Hwalk. exact Hlast.
Qed.

(** A folder's path, a slash, and a name. *)
Lemma locate_entry w s n p :
  locate w s = Some p -> is_folder w p = true ->
  ~ In 47%uint63 (to_list n) -> step_of (to_list n) = Into (to_list n) ->
  (Z.of_nat (length (to_list s) + S (length (to_list n))) <= Uint63.to_Z PrimString.max_length)%Z ->
  PrimInt63.eqb (last (to_list s) 0%uint63) 47 = false ->
  locate w (PrimString.cat s (PrimString.cat "/" n)) = Some (to_list n :: p).
Proof.
  intros Hs%locate_leads Hp Hslash Hstep Hlen Hl. apply locate_leads.
  assert (Hcat : forall a b, (Z.of_nat (length (to_list a) + length (to_list b)) <= Uint63.to_Z PrimString.max_length)%Z ->
      to_list (PrimString.cat a b) = to_list a ++ to_list b).
  { intros a b Hab. rewrite cat_spec. apply firstn_all2. rewrite length_app. unfold char63 in *. lia. }
  assert (Hinner : to_list (PrimString.cat "/" n) = 47%uint63 :: to_list n).
  { rewrite Hcat; [ reflexivity |]. change (length (to_list "/")) with 1. unfold char63 in *. lia. }
  rewrite Hcat by (rewrite Hinner; cbn [length]; exact Hlen). rewrite Hinner.
  replace (to_list s ++ 47%uint63 :: to_list n) with (entry (to_list s) (to_list n)); [ now apply leads_entry |].
  unfold entry. destruct Hs as (Hne & _).
  replace (PrimInt63.eqb _ 47) with false by (symmetry; exact Hl). now destruct (to_list s).
Qed.

(** A path leads where it did when there are more folders. *)
Lemma walk_more t t' l : (forall p, folder_in t p = true -> folder_in t' p = true) ->
  forall here p, walk t here l = Some p -> walk t' here l = Some p.
Proof.
  intros Hmore. induction l as [| n l IH]; intros here p; cbn; [ auto |].
  destruct (folder_in t here) eqn:Hh; [| discriminate ]. rewrite (Hmore _ Hh). apply IH.
Qed.

(** * Temporary files *)

Lemma digits_nonempty fuel n : digits (S fuel) n <> [].
Proof. cbn. intros Hd. now apply app_eq_nil in Hd. Qed.

Lemma digits_valid fuel : forall n b, In b (digits fuel n) -> (48 <= Uint63.to_Z b < 58)%Z.
Proof.
  induction fuel as [| fuel IH]; intros n b; cbn -[Nat.div Nat.modulo Nat.ltb]; [ intros [] |].
  rewrite in_app_iff. intros [Hb | [<- | []]].
  - destruct (Nat.ltb n 10); [ destruct Hb | eapply IH, Hb ].
  - pose proof (Nat.mod_upper_bound n 10 ltac:(discriminate)).
    unfold int_of. rewrite Uint63.add_spec, Uint63.of_Z_spec, (Z.mod_small (Z.of_nat _)) by
      (change Uint63.wB with 9223372036854775808%Z; lia).
    change (Uint63.to_Z 48) with 48%Z. rewrite Z.mod_small by (change Uint63.wB with 9223372036854775808%Z; lia). lia.
Qed.

Lemma length_digits fuel : forall n, length (digits fuel n) <= fuel.
Proof.
  induction fuel as [| fuel IH]; intros n; cbn [digits]; [ apply le_n |]. rewrite length_app.
  cbn [length]. rewrite Nat.add_1_r. apply le_n_S. destruct (Nat.ltb n 10); [ apply Nat.le_0_l | apply IH ].
Qed.

(** What follows the prefix: one digit or more. *)
Lemma unused_form number taken prefix :
  exists d, unused number taken prefix = prefix ++ d /\ d <> [] /\ (forall b, In b d -> (48 <= Uint63.to_Z b < 58)%Z).
Proof.
  unfold unused. destruct (existsb _ taken).
  - eexists. split; [ reflexivity |]. split; [ discriminate |].
    intros b Hb. apply repeat_spec in Hb. subst b. change (Uint63.to_Z 48) with 48%Z. lia.
  - eexists. split; [ reflexivity |]. split; [ apply digits_nonempty | apply digits_valid ].
Qed.

Lemma unused_new number taken prefix : ~ In (unused number taken prefix) taken.
Proof.
  unfold unused. destruct (existsb _ taken) eqn:Ht; intros Hin.
  - pose proof (proj1 (list_max_le (map (@length int) taken) _) (le_n _)) as Hmax.
    rewrite Forall_forall in Hmax. specialize (Hmax _ (in_map (@length int) _ _ Hin)).
    rewrite length_app, repeat_length in Hmax. lia.
  - assert (Hyes : existsb (same_bytes (prefix ++ digits 20 number)) taken = true); [| congruence ].
    apply existsb_exists. eexists. split; [ exact Hin | now apply same_bytes_spec ].
Qed.

Lemma kept_prefix_clean prefix : ~ In 47%uint63 (kept_prefix prefix) /\ kept_prefix prefix <> [].
Proof.
  unfold kept_prefix. set (n := last _ _).
  assert (Hn : ~ In 47%uint63 n).
  { apply (split_path_clean (to_list prefix)). unfold n.
    destruct (exists_last (split_path_nonempty (to_list prefix))) as (l & x & ->). rewrite last_last.
    apply in_or_app. right. now left. }
  assert (Htmp : ~ In 47%uint63 [116; 109; 112]%uint63) by (intros [[=] | [[=] | [[=] | []]]]).
  destruct (step_of n) as [| | m] eqn:Hs; [ split; [ exact Htmp | discriminate ].. |].
  assert (Hm : m = n /\ n <> []).
  { destruct n as [| a [| b [| c n]]]; cbn in Hs; try discriminate.
    - destruct (PrimInt63.eqb a 46); [ discriminate |]. injection Hs as <-. split; [ reflexivity | discriminate ].
    - destruct (_ && _)%bool; [ discriminate |]. injection Hs as <-. split; [ reflexivity | discriminate ].
    - injection Hs as <-. split; [ reflexivity | discriminate ]. }
  destruct Hm as [-> Hne]. now split.
Qed.

(** A name with a digit at its end is a name. *)
Lemma step_of_numbered k d :
  k <> [] -> d <> [] -> (forall b, In b d -> (48 <= Uint63.to_Z b < 58)%Z) -> step_of (k ++ d) = Into (k ++ d).
Proof.
  intros Hk Hd Hdigits. destruct k as [| a [| b k]]; [ congruence | |].
  - destruct d as [| x [| y d]]; [ congruence | | reflexivity ]. cbn.
    replace (PrimInt63.eqb x 46) with false; [ now rewrite Bool.andb_false_r |].
    symmetry. apply Uint63.eqb_false_spec. intros ->. specialize (Hdigits 46%uint63 (or_introl eq_refl)).
    change (Uint63.to_Z 46) with 46%Z in Hdigits. lia.
  - destruct d as [| x d]; [ congruence |]. now destruct k.
Qed.

(** ** They are bytes, and few enough *)

Lemma split_path_in c n b : In n (split_path c) -> In b n -> In b c.
Proof.
  revert n. induction c as [| a c IH]; cbn; intros n; [ intros [<- | []] []|].
  destruct (PrimInt63.eqb a 47).
  - intros [<- | Hn] Hb; [ destruct Hb | right; now apply (IH n) ].
  - destruct (split_path c) as [| m l] eqn:Hc; intros [<- | Hn] Hb.
    + destruct Hb as [-> | []]. now left.
    + destruct Hn.
    + destruct Hb as [-> | Hb]; [ now left | right; exact (IH m (or_introl eq_refl) Hb) ].
    + right. apply (IH n); [ now right | exact Hb ].
Qed.

Lemma length_split_path c n : In n (split_path c) -> length n <= length c.
Proof.
  revert n. induction c as [| a c IH]; cbn; intros n; [ intros [<- | []]; cbn; lia |].
  destruct (PrimInt63.eqb a 47).
  - intros [<- | Hn]; [ cbn; lia | specialize (IH n Hn); lia ].
  - destruct (split_path c) as [| m l] eqn:Hc; intros [<- | Hn]; cbn.
    + lia.
    + destruct Hn.
    + specialize (IH m (or_introl eq_refl)). lia.
    + specialize (IH n (or_intror Hn)). lia.
Qed.

Lemma kept_prefix_cases prefix : In (kept_prefix prefix) (split_path (to_list prefix)) \/ kept_prefix prefix = [116; 109; 112]%uint63.
Proof.
  unfold kept_prefix. set (n := last _ _).
  assert (Hin : In n (split_path (to_list prefix))).
  { unfold n. destruct (exists_last (split_path_nonempty (to_list prefix))) as (l & x & ->). rewrite last_last.
    apply in_or_app. right. now left. }
  destruct (step_of n) as [| | m] eqn:Hs; [ now right | now right |]. left. replace m with n; [ exact Hin |].
  destruct n as [| a [| b [| c n]]]; cbn in Hs; try discriminate.
  - destruct (PrimInt63.eqb a 46); [ discriminate | now injection Hs ].
  - destruct (_ && _)%bool; [ discriminate | now injection Hs ].
  - now injection Hs.
Qed.

Lemma digit_valid b : (48 <= Uint63.to_Z b < 58)%Z -> char63_valid b.
Proof.
  intros Hb. rewrite <- (Uint63.of_to_Z b).
  assert (Hk : exists k, k < 10 /\ Uint63.to_Z b = (48 + Z.of_nat k)%Z) by (exists (Z.to_nat (Uint63.to_Z b - 48)); lia).
  destruct Hk as (k & Hk & ->). do 10 (destruct k as [| k]; [ reflexivity |]). lia.
Qed.

Lemma unused_valid number taken prefix :
  Forall char63_valid (unused number taken (kept_prefix prefix)).
Proof.
  destruct (unused_form number taken (kept_prefix prefix)) as (d & -> & _ & Hd). apply Forall_app. split.
  - destruct (kept_prefix_cases prefix) as [Hin | ->]; [| repeat constructor ].
    apply Forall_forall. intros b Hb. apply (proj1 (Forall_forall _ _) (to_list_valid prefix)).
    now apply (split_path_in _ _ _ Hin).
  - apply Forall_forall. intros b Hb. now apply digit_valid, Hd.
Qed.

Lemma length_unused number taken prefix :
  length (unused number taken (kept_prefix prefix)) <= length (to_list prefix) + length (flat_map (fun n => n) taken) + 25.
Proof.
  assert (Hkept : length (kept_prefix prefix) <= length (to_list prefix) + 3).
  { destruct (kept_prefix_cases prefix) as [Hin | ->]; [| cbn; lia ]. apply length_split_path in Hin. unfold char63 in *. lia. }
  assert (Hmax : list_max (map (@length int) taken) <= length (flat_map (fun n => n) taken)).
  { induction taken as [| n taken IH]; cbn; [ lia |]. rewrite length_app.
    change (fold_right Nat.max 0 (map (@length int) taken)) with (list_max (map (@length int) taken)). lia. }
  unfold unused. destruct (existsb _ taken); rewrite length_app.
  - rewrite repeat_length. unfold char63 in *. lia.
  - pose proof (length_digits 20 number). unfold char63 in *. lia.
Qed.

(** What [create_temp_dir] promises of the world and the path it ends with: a
    folder that was not there, in the system's folder for them, and nothing
    else changed. *)
Definition is_temporary (prefix : string) (base : location) (w w' : world) (path : string) : Prop :=
  exists p, is_there w p = false /\ within base p = true /\
    locate w' path = Some p /\ w' = add_folder p (next_luck 1 w) /\ ends_with_name path = true /\
    length (to_list path) <= length (to_list (temporary (place w))) + length (to_list prefix) +
      length (flat_map (fun n => n) (children w base)) + 26.

Lemma temporary_folder_correct prefix w base :
  locate w (temporary (place w)) = Some base -> is_folder w base = true ->
  (Z.of_nat (length (to_list (temporary (place w))) + length (to_list prefix) +
     length (flat_map (fun n => n) (children w base)) + 30) <= Uint63.to_Z PrimString.max_length)%Z ->
  exists w' path, temporary_folder prefix w = Some (w', path) /\ is_temporary prefix base w w' path.
Proof.
  intros Hbase Hfolder Hlength. unfold temporary_folder, new_temporary.
  rewrite Hbase, Hfolder. cbn [option_map fst snd]. do 2 eexists. split; [ reflexivity |].
  set (number := luck (place w) 0). set (n := unused number (children w base) (kept_prefix prefix)).
  destruct (unused_form number (children w base) (kept_prefix prefix)) as (d & Hform & Hd & Hdigits). fold n in Hform.
  destruct (kept_prefix_clean prefix) as [Hslash Hkept].
  assert (Hn : ~ In 47%uint63 n).
  { rewrite Hform. intros [Hin | Hin]%in_app_or; [ exact (Hslash Hin) |].
    specialize (Hdigits _ Hin). change (Uint63.to_Z 47) with 47%Z in Hdigits. lia. }
  exists (n :: base). split; [| split; [ apply within_spec; now exists [n] |]].
  - destruct (is_there w (n :: base)) eqn:Hthere; [| reflexivity ].
    apply children_there in Hthere. now apply unused_new in Hthere.
  - apply locate_leads in Hbase.
    assert (Hvalid : Forall char63_valid n) by apply unused_valid.
    pose proof (length_unused number (children w base) prefix) as Hln. fold n in Hln.
    set (path := entry _ n).
    assert (Hpath : length path <= length (to_list (temporary (place w))) + length (to_list prefix) +
        length (flat_map (fun n => n) (children w base)) + 26).
    { unfold path, entry. unfold char63 in *. destruct (to_list (temporary (place w))) as [| b c]; [ cbn; lia |].
      destruct (PrimInt63.eqb _ _); rewrite length_app; cbn [length]; lia. }
    assert (Hto : to_list (of_list path) = path).
    { apply to_of_list; [| unfold char63 in *; lia ].
      unfold path, entry. destruct (to_list (temporary (place w))) as [| b c] eqn:Ht; [ exact Hvalid |]. rewrite <- Ht.
      destruct (PrimInt63.eqb _ _); apply Forall_app; (split; [ apply to_list_valid |]); [ exact Hvalid |].
      constructor; [ reflexivity | exact Hvalid ]. }
    assert (Hstep : step_of n = Into n) by (rewrite Hform; now apply step_of_numbered).
    split; [| split; [ reflexivity | split; [| now rewrite Hto ]]].
    2: { unfold ends_with_name. rewrite Hto. destruct (split_path_entry (to_list (temporary (place w))) n Hn) as (l & Hl).
         unfold path. rewrite Hl, last_last. now rewrite Hstep. }
    apply locate_leads. rewrite Hto.
    set (w' := add_folder (n :: base) (next_luck 1 w)).
    assert (Hmore : forall p, folder_in (place w) p = true -> folder_in (place w') p = true).
    { intros p. rewrite !folder_in_spec. cbn. tauto. }
    apply leads_entry; [| now apply Hmore | exact Hn | exact Hstep ].
    destruct Hbase as (Hne & Hwalk). split; [ exact Hne |]. eapply walk_more; [ exact Hmore |].
    now destruct (to_list (temporary (place w))).
Qed.

(** The order is that of [luck], but it is one. *)
Lemma arrange_permutation {A} (l : list A) : forall luck, Permutation (arrange luck l) l.
Proof.
  induction l as [| x l IH]; intros luck; cbn; [ constructor |].
  eapply Permutation_trans; [ symmetry; apply Permutation_middle |].
  rewrite firstn_skipn. apply perm_skip, IH.
Qed.

Section Rules.
Context {E : Type -> Type} `{Modelled world E}.

(** [create_temp_dir] and [try_create_temp_dir] make a folder that was not
    there, in the system's folder for them, and answer with a path to it;
    nothing else changes. *)
Theorem create_temp_dir_correct `{tempFileE -< E} `{!Performs world tempFileE E} prefix w base :
  locate w (temporary (place w)) = Some base -> is_folder w base = true ->
  (Z.of_nat (length (to_list (temporary (place w))) + length (to_list prefix) +
     length (flat_map (fun n => n) (children w base)) + 30) <= Uint63.to_Z PrimString.max_length)%Z ->
  spec (create_temp_dir prefix) w (is_temporary prefix base w).
Proof.
  intros Hbase Hfolder Hlength. destruct (temporary_folder_correct prefix w base Hbase Hfolder Hlength) as (w' & path & Hmade & Hpath).
  apply (spec_perform (CreateTempDir prefix)). cbn -[temporary_folder]. now rewrite Hmade.
Qed.
Theorem try_create_temp_dir_correct `{tempFileE -< E} `{!Performs world tempFileE E} prefix w base :
  locate w (temporary (place w)) = Some base -> is_folder w base = true ->
  (Z.of_nat (length (to_list (temporary (place w))) + length (to_list prefix) +
     length (flat_map (fun n => n) (children w base)) + 30) <= Uint63.to_Z PrimString.max_length)%Z ->
  spec (try_create_temp_dir prefix) w (fun w' made => exists path, made = Some path /\ is_temporary prefix base w w' path).
Proof.
  intros Hbase Hfolder Hlength. destruct (temporary_folder_correct prefix w base Hbase Hfolder Hlength) as (w' & path & Hmade & Hpath).
  apply (spec_perform (TryCreateTempDir prefix)). cbn -[temporary_folder]. rewrite Hmade. now exists path.
Qed.

(** [remove_directory] leaves nothing at [p] or in it, and all else. *)
Theorem remove_directory_correct `{dirE -< E} `{!Performs world dirE E} path w p :
  locate w path = Some p -> ends_with_name path = true -> keeps_current w path = true ->
  spec (remove_directory path) w (fun w' removed => removed = true /\ w' = remove_all p w).
Proof.
  intros Hp Hname Hkeeps. apply (spec_perform (RemoveDirectory path)). cbn. now rewrite Hname, Hkeeps, Hp.
Qed.

Lemma lookup_filter f q l :
  lookup_name q (filter (fun qi => f (fst qi)) l) = if f q then lookup_name q l else None.
Proof.
  induction l as [| [r i] l IH]; cbn; [ now destruct (f q) |].
  destruct (same_path q r) eqn:Hq.
  - apply same_path_spec in Hq. subst r. destruct (f q) eqn:Hf; cbn; [ now rewrite same_path_refl | exact IH ].
  - destruct (f r); cbn; [ now rewrite Hq | exact IH ].
Qed.

Lemma remove_all_there p w q : p <> [] -> is_there (remove_all p w) q = (is_there w q && negb (within p q))%bool.
Proof.
  intros Hp. unfold is_there, remove_all, is_folder. cbn.
  rewrite (lookup_filter (fun q => negb (within p q))).
  assert (Hf : folder_in {| folders := filter (fun q => negb (within p q)) (folders (place w)); current := current (place w);
                            temporary := temporary (place w); luck := luck (place w) |} q
               = (folder_in (place w) q && negb (within p q))%bool).
  { apply Bool.eq_true_iff_eq. rewrite Bool.andb_true_iff, !folder_in_spec. cbn. rewrite filter_In. split; [| tauto ].
    intros [-> | ?]; [| tauto ]. split; [ now left |]. cbn. destruct p; [ congruence | reflexivity ]. }
  rewrite Hf. destruct (negb (within p q)); [ now rewrite !Bool.andb_true_r |]. now rewrite !Bool.andb_false_r.
Qed.

(** [list_directory] answers with each name in the folder, in some order. *)
Theorem list_directory_correct `{dirE -< E} `{!Performs world dirE E} path w p :
  locate w path = Some p -> is_folder w p = true -> (Z.of_nat (length (children w p)) <= 65536)%Z ->
  spec (list_directory path) w (fun w' l =>
    Permutation l (map of_list (children w p)) /\ w' = next_luck (length (children w p)) w).
Proof.
  intros Hp Hfolder Hfew. apply (spec_perform (ListDirectory path)). cbn. rewrite Hp, Hfolder. split; [| reflexivity ].
  rewrite firstn_all2; [ apply Permutation_map, arrange_permutation |].
  rewrite (Permutation_length (arrange_permutation _ _)). unfold nat_of. change (Uint63.to_Z 65536) with 65536%Z. lia.
Qed.

(** And [try_list_directory] with [None] where there is no folder. *)
Theorem try_list_directory_correct `{dirE -< E} `{!Performs world dirE E} path w :
  spec (try_list_directory path) w (fun w' answer =>
    match answer with
    | Some l => exists p, locate w path = Some p /\ is_folder w p = true /\ Permutation l (map of_list (children w p))
    | None => folder_at w path = false \/ exists p, locate w path = Some p /\ (65536 < Z.of_nat (length (children w p)))%Z
    end /\ names w' = names w /\ files w' = files w /\ folders (place w') = folders (place w)).
Proof.
  apply (spec_perform (TryListDirectory path)). cbn -[nat_of]. unfold folder_at.
  destruct (locate w path) as [p |] eqn:Hp; [| split; [ now left | auto ]].
  destruct (is_folder w p) eqn:Hfolder; [| split; [ now left | auto ]].
  destruct (Nat.leb_spec (length (children w p)) (nat_of 65536)) as [_ | Hmany]; (split; [| auto ]).
  - exists p. repeat split; auto. apply Permutation_map, arrange_permutation.
  - right. exists p. split; [ reflexivity |]. unfold nat_of in Hmany. change (Uint63.to_Z 65536) with 65536%Z in Hmany. lia.
Qed.

(** ** Whole files that may not be there ([IODefs.v]) *)

Lemma spec_try_read `{fileE -< E} `{!Performs world fileE E} path w (Q : world -> option string -> Prop) :
  Q w (whole_file w path) -> spec (try_read path) w Q.
Proof. exact (spec_perform (TryReadFile path) w Q). Qed.

Lemma spec_try_write_file `{fileE -< E} `{!Performs world fileE E} path s w (Q : world -> bool -> Prop) :
  Q (put_file path (to_list s) w) (can_write w path) -> spec (try_write_file path s) w Q.
Proof. exact (spec_perform (TryWriteFile path s) w Q). Qed.

Lemma spec_try_append_file `{fileE -< E} `{!Performs world fileE E} path s w (Q : world -> bool -> Prop) :
  Q (append_to path s w) (can_write w path) -> spec (try_append_file path s) w Q.
Proof. exact (spec_perform (TryAppendFile path s) w Q). Qed.

Lemma spec_try_remove_file `{fileE -< E} `{!Performs world fileE E} path w (Q : world -> bool -> Prop) :
  ends_with_name path = true -> keeps_current w path = true ->
  (let (w', a) := remove_at path w in Q w' a) -> spec (try_remove_file path) w Q.
Proof.
  intros Hname Hkeeps HQ. apply (spec_perform (TryRemoveFile path)). unfold perform, fileE_model, promised.
  cbn -[ends_with_name keeps_current remove_at]. now rewrite Hname, Hkeeps.
Qed.

(** A file that could be written has what was written; the files of [w] must
    have contents, as those of a real one do. *)
Lemma contents_put_file path c w :
  can_write w path = true -> (forall p i, lookup_name p (names w) = Some i -> i < length (files w)) ->
  contents (put_file path c w) path = Some c.
Proof.
  unfold can_write, put_file, contents, file_at, add_file, room_at. intros Hcan Hfiles.
  destruct (locate w path) as [p |] eqn:Hp; [| discriminate Hcan ].
  destruct (lookup_name p (names w)) as [i |] eqn:Hi.
  - change (locate (set_contents i c w) path) with (locate w path). rewrite Hp. cbn. rewrite Hi.
    apply nth_error_replace_eq. eapply Hfiles, Hi.
  - destruct (is_folder w p); [ discriminate Hcan |].
    change (locate (new_file p c w) path) with (locate w path). rewrite Hp. cbn. rewrite same_path_refl.
    now rewrite nth_error_app2, Nat.sub_diag by lia.
Qed.

End Rules.
