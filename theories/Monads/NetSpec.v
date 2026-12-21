(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Total-correctness specifications for programs on connections, in the model
   of [NetModel.v].  [Model.v] has [spec] and the rules every program shares.

   [spec_receive] and [spec_send] are the rules of a connection in good order
   ([steady]); any other event has [spec_perform].

   Then [receive_exactly] and [receive_all] are proved to answer with the bytes
   they are for, however those are divided on their way.

   Not extracted.
*)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString Lia ZifyUint63.
From Crane Require Import Monads.ITree Monads.NetDefs Monads.NetModel.
Import ListNotations.
Local Abbreviation length := List.length.
#[local] Arguments Uint63.to_Z : simpl never.
#[local] Arguments Uint63.of_Z : simpl never.
#[local] Arguments nat_of : simpl never.
#[local] Arguments int_of : simpl never.
#[local] Arguments read_count : simpl never.

(** * Connections in good order *)

(** [c] is open and not broken, with no time limit; [s] is its socket. *)
Definition steady (w : world) (c : connection) (s : socket) : Prop :=
  living w c = Some s /\ limited s = false /\ snd (heard w s) <> Broken.

(** [w'] is [w] but for [count] more bytes received by [c], whose socket was
    [s], and for the luck to come. *)
Definition received_more (c : connection) (s : socket) (count : nat) (w w' : world) : Prop :=
  servers w' = servers w /\ visitors w' = visitors w /\ free w' = free w /\ listeners w' = listeners w /\
  sockets w' = sockets (set_socket c (with_taken s count) w).

Lemma living_there w i s : living w (model_connection i) = Some s -> nth_error (sockets w) i = Some s /\ state s = Living.
Proof.
  cbn. destruct (nth_error (sockets w) i) as [o |]; [| discriminate ].
  destruct (state o) eqn:Ho; [| discriminate | discriminate ]. intros [= <-]. now split.
Qed.

Lemma with_taken_add s a b : with_taken (with_taken s a) b = with_taken s (a + b).
Proof. unfold with_taken. cbn. now rewrite Nat.add_assoc. Qed.

Lemma received_none c s w : living w c = Some s -> received_more c s 0 w w.
Proof.
  destruct c as [i]. intros [Hs _]%living_there. repeat split. cbn. symmetry. apply replace_same.
  rewrite Hs. destruct s. unfold with_taken. cbn. now rewrite Nat.add_0_r.
Qed.

Lemma received_living c s a w w' :
  living w c = Some s -> received_more c s a w w' -> living w' c = Some (with_taken s a).
Proof.
  destruct c as [i]. intros [Hs Hl]%living_there (_ & _ & _ & _ & Hw). cbn in *.
  rewrite Hw, nth_error_replace_eq by (apply nth_error_Some; congruence). cbn. now rewrite Hl.
Qed.

(** Receiving does not change what the other side says. *)
Lemma received_heard c s a w w' :
  living w c = Some s -> received_more c s a w w' -> heard w' (with_taken s a) = heard w s.
Proof.
  destruct c as [i]. intros [Hs Hl]%living_there (_ & _ & _ & _ & Hw). cbn in Hw.
  unfold heard. cbn. destruct (other s) as [p | j]; [ reflexivity |]. rewrite Hw.
  destruct (Nat.eq_dec i j) as [<- | Hij].
  - rewrite nth_error_replace_eq by (apply nth_error_Some; congruence). rewrite Hs. cbn. now rewrite Hl.
  - now rewrite nth_error_replace_ne by exact Hij.
Qed.

Lemma received_coming c s a w w' :
  living w c = Some s -> received_more c s a w w' -> coming w' (with_taken s a) = skipn a (coming w s).
Proof.
  intros Hs Hw. unfold coming. rewrite (received_heard c s a w w' Hs Hw), skipn_skipn. cbn. f_equal. lia.
Qed.

Lemma received_steady c s a w w' : steady w c s -> received_more c s a w w' -> steady w' c (with_taken s a).
Proof.
  intros (Hs & Hl & Hb) Hw. split; [ eapply received_living; eassumption |]. split; [ exact Hl |].
  now rewrite (received_heard c s a w w' Hs Hw).
Qed.

Lemma received_trans c s a b w w' w'' :
  living w c = Some s -> received_more c s a w w' -> received_more c (with_taken s a) b w' w'' ->
  received_more c s (a + b) w w''.
Proof.
  destruct c as [i]. intros Hs (H1 & H2 & H3 & H4 & H5) (K1 & K2 & K3 & K4 & K5). cbn in *.
  repeat split; try congruence. now rewrite K5, H5, replace_replace, with_taken_add.
Qed.

(** * Rules for the events *)

Section Rules.
Context {E : Type -> Type} `{Modelled world E} `{networkE -< E} `{!Performs world networkE E}.

(** Something is coming, or the other side has finished: then [receive]
    answers with one byte or more of what is coming, as many as luck has it, or
    with none at the end. *)
Lemma spec_receive c n w s (Q : world -> option string -> Prop) :
  steady w c s -> Forall char63_valid (coming w s) -> 0 < nat_of n ->
  (coming w s = [] -> snd (heard w s) = Finished) ->
  (forall w' got,
     received_more c s (length (to_list got)) w w' ->
     to_list got = firstn (length (to_list got)) (coming w s) ->
     length (to_list got) <= nat_of n -> (to_list got = [] -> coming w s = []) ->
     Q w' (Some got)) ->
  spec (receive c n) w Q.
Proof.
  intros (Hs & Hl & Hb) Hvalid Hn Hend HQ. apply spec_perform. cbn. unfold receiving. rewrite Hs.
  replace (PrimInt63.eqb n 0) with false.
  2: { symmetry. apply Uint63.eqb_false_spec. intros ->. now apply Nat.lt_irrefl in Hn. }
  rewrite Hl. replace (match snd (heard w s) with Broken => true | _ => false end) with false
    by (destruct (snd (heard w s)); congruence).
  cbn [orb andb]. destruct (coming w s) as [| b l] eqn:Hc.
  - rewrite Hend by reflexivity. apply HQ; try reflexivity; [| apply Nat.le_0_l ].
    change (received_more c s 0 w (next_luck w)). destruct (received_none c s w Hs) as (_ & _ & _ & _ & H5).
    repeat split. exact H5.
  - set (count := Nat.min _ _).
    assert (Hcount : 0 < count /\ count <= nat_of n /\ count <= length (b :: l) /\ count <= nat_of PrimString.max_length).
    { assert (Hread : 0 < read_count n /\ read_count n <= nat_of n /\ read_count n <= nat_of PrimString.max_length).
      { assert (0 < nat_of PrimString.max_length) by (apply Nat.ltb_lt; vm_compute; reflexivity).
        unfold read_count. rewrite leb_nat. destruct (Nat.leb_spec (nat_of n) (nat_of PrimString.max_length)); lia. }
      unfold count. cbn [length]. lia. }
    clearbody count.
    assert (Hgot : to_list (of_list (firstn count (b :: l))) = firstn count (b :: l)).
    { apply to_of_list; [ now apply firstn_valid |]. rewrite length_firstn.
      unfold nat_of in Hcount. change (Uint63.to_Z PrimString.max_length) with 16777211%Z in *. lia. }
    assert (Hlen : length (to_list (of_list (firstn count (b :: l)))) = count)
      by (rewrite Hgot, length_firstn; lia).
    apply HQ; rewrite ?Hlen; [| exact Hgot | lia |].
    + destruct c as [i]. repeat split.
    + rewrite Hgot. destruct count; [ lia | discriminate ].
Qed.

(** A connection in good order takes all it is given, when the other side
    still listens. *)
Lemma spec_send c b w s (Q : world -> bool -> Prop) :
  steady w c s -> finished s = false -> listened_to w s = true -> to_list b <> [] ->
  Q (set_socket c (with_sent s (to_list b)) (next_luck w)) true ->
  spec (send c b) w Q.
Proof.
  intros (Hs & _) Hf Ho Hb HQ. apply spec_perform. cbn. unfold sending.
  destruct (to_list b); [ congruence |]. now rewrite Hs, Hf, Ho.
Qed.

(** * Receiving a given amount *)

Lemma length_cat a b :
  length (to_list a) + length (to_list b) <= nat_of PrimString.max_length ->
  to_list (PrimString.cat a b) = to_list a ++ to_list b.
Proof. intros Hle. rewrite cat_spec. apply firstn_all2. rewrite length_app. exact Hle. Qed.

(** What [sofar] and then [more] are of the bytes coming. *)
Lemma received_next {A} (l a b : list A) :
  a = firstn (length a) l -> b = firstn (length b) (skipn (length a) l) -> a ++ b = firstn (length a + length b) l.
Proof.
  intros Ha Hb. rewrite <- (firstn_skipn (length a) l) at 1. rewrite <- Ha.
  rewrite firstn_app_2. now rewrite <- Hb.
Qed.

(** [receive_exactly] answers with the next [n] bytes, if there are so many. *)
Theorem receive_exactly_correct c n w s :
  steady w c s -> Forall char63_valid (coming w s) ->
  nat_of n <= length (coming w s) -> nat_of n <= nat_of PrimString.max_length ->
  spec (receive_exactly c n) w (fun w' got =>
    received_more c s (nat_of n) w w' /\
    exists b, got = Some b /\ to_list b = firstn (nat_of n) (coming w s)).
Proof.
  intros Hw Hvalid Hn Hmax. unfold receive_exactly.
  replace (PrimInt63.leb n 16777211) with true by (rewrite leb_nat; symmetry; now apply Nat.leb_le).
  apply (spec_iter _ (fun sofar w' =>
      received_more c s (length (to_list sofar)) w w' /\
      to_list sofar = firstn (length (to_list sofar)) (coming w s) /\ length (to_list sofar) <= nat_of n)
    (fun sofar => nat_of n - length (to_list sofar))).
  2: { split; [ apply received_none, Hw | split; [ reflexivity | apply Nat.le_0_l ]]. }
  intros sofar w1 (Hw1 & Hsofar & Hle). unfold receive_more. rewrite leb_nat, nat_of_length.
  destruct (Nat.leb_spec (nat_of n) (length (to_list sofar))) as [Hdone | Hmore].
  - apply spec_ret. assert (Heq : length (to_list sofar) = nat_of n) by (apply Nat.le_antisymm; assumption).
    rewrite Heq in *. split; [ exact Hw1 |]. exists sofar. now split.
  - assert (Hleft : nat_of (PrimInt63.sub n (PrimString.length sofar)) = nat_of n - length (to_list sofar))
      by (rewrite nat_of_sub; rewrite nat_of_length; lia).
    apply spec_bind. destruct Hw as (Hs & Hw).
    pose proof (received_coming c s _ w w1 Hs Hw1) as Hc1.
    assert (Hlen : length (skipn (length (to_list sofar)) (coming w s)) > 0) by (rewrite length_skipn; lia).
    eapply spec_receive; [ eapply received_steady; [ split; eassumption | exact Hw1 ] | | lia | |].
    + rewrite Hc1. now apply skipn_valid.
    + rewrite Hc1. intros Hnil. rewrite Hnil in Hlen. now apply Nat.nlt_0_r in Hlen.
    + rewrite Hc1. intros w2 got Hw2 Hgot Hcount Hnonempty. rewrite Hleft in Hcount.
      apply spec_ret. cbv beta iota.
      replace (PrimInt63.eqb (PrimString.length got) 0) with false.
      2: { symmetry. apply Uint63.eqb_false_spec. intros Hnone. pose proof (nat_of_length got) as Hz. rewrite Hnone in Hz.
           symmetry in Hz. apply length_zero_iff_nil, Hnonempty in Hz. rewrite Hz in Hlen. now apply Nat.nlt_0_r in Hlen. }
      assert (Hpos : 0 < length (to_list got)).
      { destruct (to_list got); [ rewrite Hnonempty in Hlen by reflexivity; now apply Nat.nlt_0_r in Hlen | apply Nat.lt_0_succ ]. }
      rewrite length_cat, length_app by lia.
      split; [ split; [ eapply received_trans; eassumption | split; [ now apply received_next | lia ]] | lia ].
Qed.

(** [receive_all] answers with all that is coming, if the other side has
    finished and it is not more than [limit]. *)
Theorem receive_all_correct c limit w s :
  steady w c s -> Forall char63_valid (coming w s) -> snd (heard w s) = Finished ->
  length (coming w s) <= nat_of limit -> length (coming w s) <= nat_of PrimString.max_length ->
  spec (receive_all c limit) w (fun w' got =>
    received_more c s (length (coming w s)) w w' /\
    exists b, got = Some b /\ to_list b = coming w s).
Proof.
  intros Hw Hvalid Hend Hlimit Hmax. unfold receive_all.
  set (most := if PrimInt63.leb limit 16777211 then limit else 16777211%uint63).
  assert (Hmost : length (coming w s) <= nat_of most).
  { unfold most. destruct (PrimInt63.leb limit 16777211); assumption. }
  clearbody most.
  apply (spec_iter _ (fun sofar w' =>
      received_more c s (length (to_list sofar)) w w' /\
      to_list sofar = firstn (length (to_list sofar)) (coming w s))
    (fun sofar => length (coming w s) - length (to_list sofar))).
  2: { split; [ apply received_none, Hw | reflexivity ]. }
  intros sofar w1 (Hw1 & Hsofar). unfold receive_rest. apply spec_bind. destruct Hw as (Hs & Hw).
  pose proof (received_coming c s _ w w1 Hs Hw1) as Hc1.
  assert (Hle : length (to_list sofar) <= length (coming w s))
    by (rewrite Hsofar, length_firstn; apply Nat.le_min_r).
  eapply spec_receive; [ eapply received_steady; [ split; eassumption | exact Hw1 ] | | | |].
  - rewrite Hc1. now apply skipn_valid.
  - unfold nat_of. change (Uint63.to_Z 65536) with 65536%Z. lia.
  - intros _. now rewrite (received_heard c s _ w w1 Hs Hw1).
  - rewrite Hc1. intros w2 got Hw2 Hgot _ Hnonempty. apply spec_ret. cbv beta iota.
    destruct (PrimInt63.eqb (PrimString.length got) 0) eqn:Hzero.
    + apply Uint63.eqb_spec in Hzero. pose proof (nat_of_length got) as Hz. rewrite Hzero in Hz. symmetry in Hz.
      assert (Hall : length (to_list sofar) = length (coming w s)).
      { apply length_zero_iff_nil, Hnonempty in Hz. apply (f_equal (@List.length _)) in Hz.
        rewrite length_skipn in Hz. cbn in Hz. lia. }
      split.
      * change (nat_of 0) with 0 in Hz. rewrite <- Hall, <- (Nat.add_0_r (length (to_list sofar))), <- Hz.
        eapply received_trans; eassumption.
      * exists sofar. split; [ reflexivity |]. rewrite Hsofar, Hall. apply firstn_all.
    + assert (Hpos : length (to_list got) <> 0).
      { rewrite <- nat_of_length. intros Hnone. apply Uint63.eqb_false_spec in Hzero. apply Hzero, Uint63.to_Z_inj.
        change (Uint63.to_Z 0) with 0%Z. rewrite to_Z_nat_of, Hnone. reflexivity. }
      assert (Hfits : length (to_list sofar) + length (to_list got) <= length (coming w s)).
      { apply (f_equal (@List.length _)) in Hgot. rewrite length_firstn, length_skipn in Hgot. lia. }
      rewrite leb_nat, nat_of_sub, !nat_of_length by (rewrite nat_of_length; lia).
      destruct (Nat.leb_spec (length (to_list got)) (nat_of most - length (to_list sofar))); [| lia ].
      rewrite length_cat, length_app by lia.
      split; [ split; [ eapply received_trans; eassumption | now apply received_next ] | lia ].
Qed.

End Rules.
