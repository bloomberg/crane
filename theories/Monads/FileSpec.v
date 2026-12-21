(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Total-correctness specifications for programs on files, in the model of
   [FileModel.v].

   [spec t w Q] says that [t], run in the world [w], ends in a world and with
   a result satisfying [Q].  A proof follows the program: [spec_bind] at a
   [;;], [spec_ret] at a [Ret], [spec_iter] at a loop, and at an operation
   its rule, or [spec_perform], which gives what the model computes.  A
   program that ends on given files can also just be run, by [spec_exec].

   Then the operations [FileDefs.v] defines by others, [read_bytes_at] and its
   kin, [insert_into_file] and [delete_from_file], are proved to do what they
   say.

   Not extracted.
*)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString Lia ZifyUint63 Wf_nat.
From ITree Require Import ITree ITreeFacts Events.State Events.StateFacts.
From Crane Require Import Monads.ITree Monads.IODefs Monads.FileDefs Monads.FileModel.
Import ListNotations.
Local Abbreviation length := List.length.
#[local] Arguments Uint63.to_Z : simpl never.
#[local] Arguments Uint63.of_Z : simpl never.
#[local] Arguments nat_of : simpl never.
#[local] Arguments int_of : simpl never.
#[local] Arguments read_count : simpl never.

(** An event of [D] does in a larger family [E] what it does in [D]. *)
Class Performs (D E : Type -> Type) `{D -< E} `{Modelled D} `{Modelled E} : Prop :=
  performs : forall T (e : D T) w, perform (subevent T e) w = perform e w.

#[export] Instance performs_id {E} `{Modelled E} : Performs E E.
Proof. intros T e w. reflexivity. Qed.
#[export] Instance performs_inl {D E F} `{Performs D E} `{Modelled F} : Performs D (E +' F).
Proof. intros T e w. exact (@performs D E _ _ _ _ T e w). Qed.
#[export] Instance performs_inr {D E F} `{Performs D F} `{Modelled E} : Performs D (E +' F).
Proof. intros T e w. exact (@performs D F _ _ _ _ T e w). Qed.

(** * Rules for programs *)

Section Spec.
Context {E : Type -> Type} `{Modelled E}.

(** [t], run in [w], ends in a world and with a result satisfying [Q]. *)
Definition spec {A} (t : itree E A) (w : world) (Q : world -> A -> Prop) : Prop :=
  exists w' a, run t w ≈ ITreeDefinition.Ret (w', a) /\ Q w' a.

(** A pure value leaves the world as it is. *)
Lemma spec_ret {A} (a : A) w (Q : world -> A -> Prop) : Q w a -> spec (Ret a) w Q.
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
Lemma spec_weaken {A} (t : itree E A) w (Q Q' : world -> A -> Prop) :
  (forall w' a, Q w' a -> Q' w' a) -> spec t w Q -> spec t w Q'.
Proof. intros HQ (w' & a & Ht & Ha). exists w', a. auto. Qed.

(** A program may be replaced by an equivalent one. *)
Lemma spec_eutt {A} (t t' : itree E A) w Q : t ≈ t' -> spec t' w Q -> spec t w Q.
Proof.
  intros Ht (w' & a & Hr & HQ). exists w', a. split; [| exact HQ ]. unfold run in *. rewrite Ht. exact Hr.
Qed.

(** Any event does what the model says. *)
Lemma spec_perform {D A} `{D -< E} `{Modelled D} `{!Performs D E} (e : D A) w (Q : world -> A -> Prop) :
  (let (w', a) := perform e w in Q w' a) -> spec (embed e) w Q.
Proof.
  intros HQ. destruct (perform e w) as [w' a] eqn:He. exists w', a. split; [| exact HQ ].
  unfold run, embed, Embeddable_itree. rewrite interp_state_trigger. unfold handle_event.
  rewrite performs, He. reflexivity.
Qed.

(** A loop, with an invariant [I] on its state and the world, and a [measure]
    each step that goes on makes smaller. *)
Lemma spec_iter {S A} (step : S -> itree E (S + A)) (I : S -> world -> Prop) (measure : S -> nat) Q :
  (forall s w, I s w ->
     spec (step s) w (fun w' r =>
       match r with inl s' => I s' w' /\ measure s' < measure s | inr a => Q w' a end)) ->
  forall s w, I s w -> spec (ITree.iter step s) w Q.
Proof.
  intros Hstep s. remember (measure s) as n eqn:Hn. revert s Hn.
  induction n as [n IH] using lt_wf_ind. intros s -> w HI.
  eapply spec_eutt; [ rewrite unfold_iter; reflexivity |].
  apply spec_bind. eapply spec_weaken; [| apply Hstep, HI ]. intros w' [s' | a] Hr; cbn beta iota.
  - destruct Hr as [HI' Hlt]. eapply spec_eutt; [ apply tau_eutt |]. eapply IH; eauto.
  - apply spec_ret. exact Hr.
Qed.

(** A program that runs to its end satisfies what the end does. *)
Lemma spec_exec {A} (fuel : nat) (t : itree E A) w (Q : world -> A -> Prop) :
  match exec fuel t w with Some (w', a) => Q w' a | None => False end -> spec t w Q.
Proof.
  revert t w. induction fuel as [| fuel IH]; intros t w; [ intros [] |]. cbn [exec].
  intros Hr. eapply spec_eutt; [ rewrite (itree_eta t); reflexivity |]. revert Hr.
  destruct (observe t) as [a | t' | X e k]; intros Hr.
  - apply (spec_ret a). exact Hr.
  - eapply spec_eutt; [ apply tau_eutt |]. apply IH. exact Hr.
  - destruct (perform e w) as [w1 x] eqn:He. destruct (IH _ _ Hr) as (w2 & a & Hk & HQ).
    exists w2, a. split; [| exact HQ ].
    unfold run in *. rewrite interp_state_vis. unfold handle_event at 1. rewrite He.
    rewrite bind_ret_l, tau_eutt. exact Hk.
Qed.

End Spec.

(** * Facts of the model *)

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

Lemma contents_of_set_eq w i c : i < length (files w) -> contents_of (set_contents i c w) i = c.
Proof.
  intros Hi. unfold contents_of. cbn. apply nth_error_nth. apply nth_error_replace_eq, Hi.
Qed.

Lemma nat_of_int_of n : (Z.of_nat n < Uint63.wB)%Z -> nat_of (int_of n) = n.
Proof. intros Hn. unfold nat_of, int_of. rewrite Uint63.of_Z_spec, Z.mod_small by lia. lia. Qed.

Lemma int_of_nat_of n : int_of (nat_of n) = n.
Proof.
  unfold nat_of, int_of. pose proof (Uint63.to_Z_bounded n). rewrite Z2Nat.id by lia. apply Uint63.of_to_Z.
Qed.

(** What a handle's cursor and a file's contents do not have to do with each
    other. *)
Lemma opened_set_contents w f i c : opened (set_contents i c w) f = opened w f.
Proof. destruct f. reflexivity. Qed.

Lemma contents_of_move w f o n i : contents_of (move_cursor f o n w) i = contents_of w i.
Proof. destruct f. reflexivity. Qed.

Lemma opened_move w f o o' n :
  opened w f = Some o' ->
  opened (move_cursor f o n w) f = Some {| opened_file := opened_file o; cursor := n; opened_for := opened_for o |}.
Proof.
  destruct f as [h]. unfold opened, move_cursor, set_opened. cbn. intros Ho.
  rewrite nth_error_replace_eq; [ reflexivity |]. apply nth_error_Some. destruct (nth_error (handles w) h); discriminate.
Qed.

(** Moving a cursor twice, the file changing between, is moving it once. *)
Lemma move_back w f o m n c :
  opened w f = Some o ->
  move_cursor f {| opened_file := opened_file o; cursor := m; opened_for := opened_for o |} (cursor o)
    (move_cursor f o n (set_contents (opened_file o) c w)) = set_contents (opened_file o) c w.
Proof.
  destruct f as [h], o as [i p a]. unfold opened, move_cursor, set_opened, set_contents. cbn. intros Ho.
  rewrite replace_replace, (replace_same (handles w)); [ reflexivity |]. destruct (nth_error (handles w) h); congruence.
Qed.

Lemma set_contents_same w i : set_contents i (contents_of w i) w = w.
Proof.
  destruct w as [ns fs hs]. unfold set_contents, contents_of. cbn. f_equal.
  revert i. induction fs as [| c fs IH]; intros [| i]; cbn; f_equal; auto.
Qed.

Lemma set_contents_twice w i c c' : set_contents i c (set_contents i c' w) = set_contents i c w.
Proof. unfold set_contents. cbn. rewrite replace_replace. reflexivity. Qed.

(** ** Bytes *)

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

Lemma insert_valid n new c :
  Forall char63_valid new -> Forall char63_valid c -> Forall char63_valid (insert n new c).
Proof. intros Hnew Hc. unfold insert. rewrite !Forall_app. auto using firstn_valid, skipn_valid. Qed.

Lemma delete_valid n count c : Forall char63_valid c -> Forall char63_valid (delete n count c).
Proof. intros Hc. unfold delete. rewrite Forall_app. auto using firstn_valid, skipn_valid. Qed.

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

(** What was inserted is what is deleted there. *)
Lemma delete_insert n new c : n <= length c -> delete n (length new) (insert n new c) = c.
Proof.
  intros Hn. unfold delete, insert.
  assert (Hl : length (firstn n c) = n) by (rewrite length_firstn; lia).
  rewrite firstn_app, Hl, Nat.sub_diag, firstn_O, app_nil_r, firstn_firstn, Nat.min_id.
  rewrite skipn_app, Hl, (skipn_all2 (firstn n c)) by lia. cbn [app].
  replace (n + length new - n) with (length new) by lia.
  rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. apply firstn_skipn.
Qed.

Lemma resized_shorter n c : n <= length c -> resized n c = firstn n c.
Proof. intros Hn. unfold resized. replace (n - length c) with 0 by lia. apply app_nil_r. Qed.

Lemma overwrite_nonempty n new c :
  new <> [] -> overwrite n new c = resized n c ++ new ++ skipn (n + length new) c.
Proof. destruct new; [ contradiction | reflexivity ]. Qed.

Lemma length_resized n c : length (resized n c) = n.
Proof. unfold resized. rewrite length_app, length_firstn, repeat_length. lia. Qed.

(** * Rules for operations

    A handle [f] is open as [o], on the file [opened_file o].  The operations
    that name a position leave its cursor, and so the world but for the
    file. *)

Section Operations.
Context {E : Type -> Type} `{Modelled E} `{fileHandleE -< E} `{!Performs fileHandleE E}.

Lemma spec_open_for_editing path w (Q : world -> option file_handle -> Prop) :
  (let (w', a) := open_in path Editing w in Q w' a) -> spec (open_for_editing path) w Q.
Proof. exact (spec_perform (OpenForEditing path) w Q). Qed.

Lemma spec_close_file f w (Q : world -> unit -> Prop) :
  Q (set_opened f None w) tt -> spec (close_file f) w Q.
Proof. exact (spec_perform (CloseFile f) w Q). Qed.

Lemma spec_file_length f w o (Q : world -> int -> Prop) :
  opened w f = Some o -> Q w (int_of (length (contents_of w (opened_file o)))) -> spec (file_length f) w Q.
Proof. intros Ho HQ. apply (spec_perform (FileLength f)). cbn. unfold with_opened. rewrite Ho. exact HQ. Qed.

Lemma spec_position f w o (Q : world -> int -> Prop) :
  opened w f = Some o -> Q w (cursor o) -> spec (position f) w Q.
Proof. intros Ho HQ. apply (spec_perform (Position f)). cbn. unfold with_opened. rewrite Ho. exact HQ. Qed.

Lemma spec_seek_to f n w o (Q : world -> bool -> Prop) :
  opened w f = Some o -> Q (move_cursor f o n w) true -> spec (seek_to f n) w Q.
Proof.
  intros Ho HQ. apply (spec_perform (SeekTo f n)). cbn -[Uint63.of_Z]. unfold seek, with_opened. rewrite Ho.
  pose proof (Uint63.to_Z_bounded n) as Hn.
  destruct (Z.leb_spec 0 (Uint63.to_Z n)) as [_ |]; [| tauto || lia ].
  destruct (Z.ltb_spec (Uint63.to_Z n) Uint63.wB) as [_ |]; [| tauto || lia ]. cbn [andb]. rewrite Uint63.of_to_Z. exact HQ.
Qed.

(** The next byte is read, if there is one, and the cursor put after it. *)
Lemma spec_read_byte f w o (Q : world -> option int -> Prop) :
  opened w f = Some o ->
  match nth_error (contents_of w (opened_file o)) (nat_of (cursor o)) with
  | Some b => Q (move_cursor f o (PrimInt63.add (cursor o) 1) w) (Some b)
  | None => Q w None
  end -> spec (read_byte f) w Q.
Proof.
  intros Ho HQ. apply (spec_perform (ReadByte f)). cbn. unfold with_opened. rewrite Ho.
  destruct (nth_error _ _); exact HQ.
Qed.

(** An operation done at a position is one that starts with the cursor there,
    and may change the file. *)
Lemma spec_at_position {A} f n (otherwise : A) (act : itree E A) w o (Q : world -> A -> Prop) :
  opened w f = Some o ->
  spec act (move_cursor f o n w) (fun w' a =>
    exists m c, w' = move_cursor f o m (set_contents (opened_file o) c w) /\ Q (set_contents (opened_file o) c w) a) ->
  spec (at_position f n otherwise act) w Q.
Proof.
  intros Ho Hact. unfold at_position. apply spec_bind. eapply spec_position; [ exact Ho |].
  apply spec_bind. eapply spec_seek_to; [ exact Ho |]. cbn beta iota.
  apply spec_bind. eapply spec_weaken; [| exact Hact ]. intros w' a (m & c & -> & HQ).
  apply spec_bind. eapply spec_seek_to.
  - eapply opened_move. rewrite opened_set_contents. exact Ho.
  - rewrite move_back by exact Ho. apply spec_ret. exact HQ.
Qed.

Local Ltac act_opened Ho :=
  cbn; unfold write_in, with_opened; erewrite opened_move by exact Ho; cbn [opened_file cursor opened_for];
  rewrite contents_of_move.

(** The byte numbered [n], if there is one. *)
Lemma spec_read_byte_at f n w o (Q : world -> option int -> Prop) :
  opened w f = Some o -> Q w (nth_error (contents_of w (opened_file o)) (nat_of n)) ->
  spec (read_byte_at f n) w Q.
Proof.
  intros Ho HQ. eapply spec_at_position; [ exact Ho |]. apply (spec_perform (ReadByte f)). act_opened Ho.
  destruct (nth_error _ _) as [b |] eqn:Hb.
  - eexists _, (contents_of w (opened_file o)). rewrite set_contents_same. split; [| exact HQ ].
    destruct f. unfold move_cursor, set_opened. cbn. rewrite replace_replace. reflexivity.
  - exists n, (contents_of w (opened_file o)). rewrite set_contents_same. split; [ reflexivity | exact HQ ].
Qed.

(** The [count] bytes from the one numbered [n]. *)
Lemma spec_read_bytes_at f n count w o (Q : world -> string -> Prop) :
  opened w f = Some o ->
  Q w (of_list (slice (nat_of n) (read_count count) (contents_of w (opened_file o)))) ->
  spec (read_bytes_at f n count) w Q.
Proof.
  intros Ho HQ. eapply spec_at_position; [ exact Ho |]. apply (spec_perform (ReadBytes f count)).
  cbn -[PrimString.max_length]. unfold with_opened. erewrite opened_move by exact Ho.
  cbn [opened_file cursor opened_for]. rewrite contents_of_move.
  eexists _, (contents_of w (opened_file o)). rewrite set_contents_same. split; [| exact HQ ].
  destruct f. unfold move_cursor, set_opened. cbn -[PrimString.max_length]. rewrite replace_replace. reflexivity.
Qed.

(** Writing through a handle open for editing overwrites. *)
Lemma spec_write_in {A} f n w o (e : fileHandleE A) new (Q : world -> A -> Prop) (yes : A) :
  opened w f = Some o -> opened_for o = Editing ->
  (forall w, perform e w = let (w', b) := write_in f w new in (w', if b : bool then yes else snd (perform e w))) ->
  Q (set_contents (opened_file o) (overwrite (nat_of n) new (contents_of w (opened_file o))) w) yes ->
  spec (embed e : itree E A) (move_cursor f o n w) (fun w' a =>
    exists m c, w' = move_cursor f o m (set_contents (opened_file o) c w) /\ Q (set_contents (opened_file o) c w) a).
Proof.
  intros Ho Hfor He HQ. apply (spec_perform e). rewrite He. act_opened Ho. rewrite Hfor.
  destruct new as [| b new].
  - exists n, (contents_of w (opened_file o)). rewrite set_contents_same. split; [ reflexivity |].
    cbn [overwrite] in HQ. rewrite set_contents_same in HQ. exact HQ.
  - eexists _, _. split; [| exact HQ ].
    destruct f. unfold move_cursor, set_opened, set_contents. cbn. rewrite replace_replace, ?Hfor. reflexivity.
Qed.

Lemma spec_write_bytes_at f n s w o (Q : world -> bool -> Prop) :
  opened w f = Some o -> opened_for o = Editing ->
  Q (set_contents (opened_file o) (overwrite (nat_of n) (to_list s) (contents_of w (opened_file o))) w) true ->
  spec (write_bytes_at f n s) w Q.
Proof.
  intros Ho Hfor HQ. eapply spec_at_position; [ exact Ho |].
  eapply (spec_write_in f n w o (WriteBytes f s)); [ exact Ho | exact Hfor | | exact HQ ].
  intros w'. cbn. destruct (write_in _ _ _) as [? []]; reflexivity.
Qed.

Lemma spec_write_byte_at f n b w o (Q : world -> bool -> Prop) :
  opened w f = Some o -> opened_for o = Editing ->
  Q (set_contents (opened_file o) (overwrite (nat_of n) [PrimInt63.land b 255] (contents_of w (opened_file o))) w) true ->
  spec (write_byte_at f n b) w Q.
Proof.
  intros Ho Hfor HQ. eapply spec_at_position; [ exact Ho |].
  eapply (spec_write_in f n w o (WriteByte f b)); [ exact Ho | exact Hfor | | exact HQ ].
  intros w'. cbn. destruct (write_in _ _ _) as [? []]; reflexivity.
Qed.

(** * Moving bytes *)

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

(** [c0] with its bytes from [stop] on moved on by [gap], and those before
    left. *)
Definition moved_up (gap stop : nat) (c0 c : bytes) : Prop :=
  firstn stop c = firstn stop c0 /\ skipn (stop + gap) c = skipn stop c0.

(** The bytes moved next are still where they were. *)
Lemma moved_up_block gap start stop c0 c :
  start < stop -> moved_up gap stop c0 c -> slice start (stop - start) c = slice start (stop - start) c0.
Proof.
  intros Hlt [Hfirst _]. unfold slice. rewrite !firstn_skipn_comm.
  replace (start + (stop - start)) with stop by lia. now rewrite Hfirst.
Qed.

Lemma moved_up_step gap start stop c0 c :
  start < stop -> stop <= length c0 -> moved_up gap stop c0 c ->
  moved_up gap start c0 (overwrite (start + gap) (slice start (stop - start) c) c).
Proof.
  intros Hlt Hstop Hc. pose proof (moved_up_block _ _ _ _ _ Hlt Hc) as Hblock. destruct Hc as [Hfirst Hskip].
  assert (Hlen : stop <= length c).
  { apply (f_equal (@List.length int)) in Hfirst. rewrite !length_firstn in Hfirst. lia. }
  assert (Hsize : length (slice start (stop - start) c) = stop - start) by (rewrite length_slice; lia).
  rewrite overwrite_nonempty by (intros He; rewrite He in Hsize; cbn in Hsize; lia). rewrite Hsize. split.
  - rewrite firstn_app, length_resized. replace (start - (start + gap)) with 0 by lia. rewrite app_nil_r.
    unfold resized. rewrite firstn_app, firstn_firstn, length_firstn.
    replace (start - Nat.min (start + gap) (length c)) with 0 by lia. rewrite app_nil_r, Nat.min_l by lia.
    replace start with (Nat.min start stop) by lia. rewrite <- !firstn_firstn. now rewrite Hfirst.
  - rewrite skipn_app, length_resized, Nat.sub_diag, skipn_all2 by (rewrite length_resized; lia). cbn [app skipn].
    replace (start + gap + (stop - start)) with (stop + gap) by lia. rewrite Hskip, Hblock.
    unfold slice. replace (skipn stop c0) with (skipn (stop - start) (skipn start c0))
      by (rewrite skipn_skipn; f_equal; lia).
    apply firstn_skipn.
Qed.

(** [c0] with its bytes from [n + gap] to [start] moved back by [gap], and
    those from [start] on left. *)
Definition moved_down (n gap start : nat) (c0 c : bytes) : Prop :=
  firstn (start - gap) c = firstn n c0 ++ slice (n + gap) (start - (n + gap)) c0 /\
  skipn start c = skipn start c0 /\ length c = length c0.

Lemma moved_down_step n gap start count c0 c :
  n + gap <= start -> 0 < count -> start + count <= length c0 -> moved_down n gap start c0 c ->
  moved_down n gap (start + count) c0 (overwrite (start - gap) (slice start count c) c).
Proof.
  intros Hstart Hcount Hend (Hfirst & Hskip & Hlen).
  assert (Hblock : slice start count c = slice start count c0) by (unfold slice; now rewrite Hskip).
  assert (Hsize : length (slice start count c) = count) by (rewrite length_slice; lia).
  rewrite overwrite_nonempty by (intros He; rewrite He in Hsize; cbn in Hsize; lia).
  rewrite Hsize, resized_shorter by lia. split; [| split].
  - rewrite app_assoc, firstn_app, length_app, length_firstn, Hsize.
    replace (start + count - gap - (Nat.min (start - gap) (length c) + count)) with 0 by lia.
    rewrite app_nil_r, firstn_all2 by (rewrite length_app, length_firstn, Hsize; lia).
    rewrite Hfirst, Hblock, <- app_assoc. f_equal.
    replace (start + count - (n + gap)) with ((start - (n + gap)) + count) by lia.
    rewrite slice_add. f_equal. f_equal. lia.
  - rewrite app_assoc, skipn_app, length_app, length_firstn, Hsize, skipn_all2, app_nil_l
      by (rewrite length_app, length_firstn, Hsize; lia).
    rewrite skipn_skipn.
    replace (start + count - (Nat.min (start - gap) (length c) + count) + (start - gap + count)) with (count + start) by lia.
    rewrite <- skipn_skipn, Hskip, skipn_skipn. f_equal. lia.
  - rewrite !length_app, length_firstn, length_skipn, Hsize. lia.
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

Lemma nat_of_block_size : Z.of_nat (nat_of block_size) = 65536%Z.
Proof. reflexivity. Qed.

(** The loops, on an open file of contents [c0]. *)
Section Loops.
Context (f : file_handle) (w : world) (o : open_file) (c0 : bytes).
Hypothesis Hopened : opened w f = Some o.
Hypothesis Hediting : opened_for o = Editing.
Hypothesis Hfile : opened_file o < length (files w).
Hypothesis Hcontents : contents_of w (opened_file o) = c0.
Hypothesis Hvalid : Forall char63_valid c0.

(** The world with contents [c] for the open file. *)
Local Abbreviation holding := (fun c => set_contents (opened_file o) c w).

Lemma spec_move_up n gap :
  nat_of n <= length c0 -> (Z.of_nat (length c0 + nat_of gap) < Uint63.wB)%Z ->
  spec (ITree.iter (move_up f n gap) (int_of (length c0))) w (fun w' moved =>
    moved = true /\ exists c, w' = holding c /\ moved_up (nat_of gap) (nat_of n) c0 c).
Proof using All.
  intros Hn Hsize.
  apply (spec_iter _ (fun stop w' => nat_of n <= nat_of stop <= length c0 /\
           exists c, w' = holding c /\ moved_up (nat_of gap) (nat_of stop) c0 c) nat_of).
  2: { rewrite nat_of_int_of by lia. split; [ lia |]. exists c0. split.
       - rewrite <- Hcontents. symmetry. apply set_contents_same.
       - split; [ reflexivity |]. rewrite !skipn_all2 by lia. reflexivity. }
  intros stop w' (Hstop & c & -> & Hc). unfold move_up. rewrite leb_nat.
  destruct (Nat.leb_spec (nat_of stop) (nat_of n)) as [Hle | Hlt].
  { apply spec_ret. split; [ reflexivity |]. exists c. replace (nat_of n) with (nat_of stop) by lia. auto. }
  set (start := if PrimInt63.leb _ _ then n else _).
  assert (Hstart : nat_of n <= nat_of start < nat_of stop /\ (Z.of_nat (nat_of stop - nat_of start) <= 65536)%Z).
  { pose proof nat_of_block_size as Hblock. unfold start. rewrite leb_nat, nat_of_sub by lia.
    destruct (Nat.leb_spec (nat_of stop - nat_of n) (nat_of block_size)); [ lia |]. rewrite nat_of_sub by lia. lia. }
  clearbody start. cbv zeta.
  apply spec_bind. eapply spec_read_bytes_at; [ rewrite opened_set_contents; exact Hopened |].
  rewrite contents_of_set_eq by exact Hfile.
  apply spec_bind. eapply spec_write_bytes_at; [ rewrite opened_set_contents; exact Hopened | exact Hediting |].
  rewrite contents_of_set_eq, set_contents_twice by exact Hfile.
  assert (Hblock : slice (nat_of start) (nat_of stop - nat_of start) c =
                   slice (nat_of start) (nat_of stop - nat_of start) c0) by (eapply moved_up_block; [ lia | exact Hc ]).
  rewrite read_count_block, nat_of_sub by (rewrite ?nat_of_sub; lia).
  rewrite Hblock, read_block, <- Hblock by (exact Hvalid || lia).
  apply spec_ret. cbn beta iota. split; [| lia ]. split; [ lia |]. eexists. split; [ reflexivity |].
  rewrite nat_of_add by (rewrite !to_Z_nat_of; lia). apply moved_up_step; [ lia | lia | exact Hc ].
Qed.

Lemma spec_move_down n gap :
  nat_of n + nat_of gap <= length c0 -> (Z.of_nat (length c0) < Uint63.wB)%Z ->
  spec (ITree.iter (move_down f gap (int_of (length c0))) (PrimInt63.add n gap)) w (fun w' moved =>
    moved = true /\ exists c, w' = holding c /\ moved_down (nat_of n) (nat_of gap) (length c0) c0 c).
Proof using All.
  intros Hn Hsize.
  assert (Hlen : nat_of (int_of (length c0)) = length c0) by (apply nat_of_int_of; lia).
  apply (spec_iter _ (fun start w' => nat_of n + nat_of gap <= nat_of start <= length c0 /\
           exists c, w' = holding c /\ moved_down (nat_of n) (nat_of gap) (nat_of start) c0 c)
           (fun start => length c0 - nat_of start)).
  2: { rewrite nat_of_add by (rewrite !to_Z_nat_of; lia). split; [ lia |]. exists c0. split.
       - rewrite <- Hcontents. symmetry. apply set_contents_same.
       - split; [| auto ]. unfold slice. rewrite Nat.sub_diag, firstn_O, app_nil_r. f_equal. lia. }
  intros start w' (Hstart & c & -> & Hc). unfold move_down. rewrite leb_nat, Hlen.
  destruct (Nat.leb_spec (length c0) (nat_of start)) as [Hle | Hlt].
  { apply spec_ret. split; [ reflexivity |]. exists c. replace (length c0) with (nat_of start) by lia. auto. }
  set (count := if PrimInt63.leb _ _ then _ else _).
  assert (Hcount : 0 < nat_of count /\ nat_of start + nat_of count <= length c0 /\ (Z.of_nat (nat_of count) <= 65536)%Z).
  { pose proof nat_of_block_size as Hblock. unfold count. rewrite leb_nat, nat_of_sub, Hlen by lia.
    destruct (Nat.leb_spec (length c0 - nat_of start) (nat_of block_size)); [ rewrite nat_of_sub |]; lia. }
  clearbody count. cbv zeta.
  apply spec_bind. eapply spec_read_bytes_at; [ rewrite opened_set_contents; exact Hopened |].
  rewrite contents_of_set_eq by exact Hfile.
  apply spec_bind. eapply spec_write_bytes_at; [ rewrite opened_set_contents; exact Hopened | exact Hediting |].
  rewrite contents_of_set_eq, set_contents_twice by exact Hfile.
  assert (Hblock : forall k, slice (nat_of start) k c = slice (nat_of start) k c0)
    by (intros k; unfold slice; now rewrite (proj1 (proj2 Hc))).
  rewrite read_count_block by lia. rewrite Hblock, read_block, <- Hblock by (exact Hvalid || lia).
  apply spec_ret. cbn beta iota. rewrite nat_of_add by (rewrite !to_Z_nat_of; lia).
  split; [| lia ]. split; [ lia |]. eexists. split; [ reflexivity |].
  rewrite nat_of_sub by lia. apply moved_down_step; [ lia | lia | lia | exact Hc ].
Qed.
End Loops.

End Operations.

(** * Inserting and deleting *)

(** The world [w'] is [w] with [c] for the contents of the file at [path]:
    every other file has the contents it had, and every open handle is as it
    was. *)
Definition only_changes (path : string) (c : bytes) (w w' : world) : Prop :=
  contents w' path = Some c /\ names w' = names w /\
  (forall q, file_at w q <> file_at w path -> contents w' q = contents w q) /\
  (forall f o, opened w f = Some o -> opened w' f = Some o).

(** The world where [path] has been opened as a new handle and closed again,
    its file changed in the meantime. *)
Lemma only_changes_reopened path i c w :
  file_at w path = Some i -> i < length (files w) ->
  only_changes path c w
    {| names := names w; files := replace i c (files w); handles := handles w ++ [None] |}.
Proof.
  intros Hi Hlt. unfold only_changes, contents, file_at in *. cbn. rewrite Hi. repeat split.
  - apply nth_error_replace_eq, Hlt.
  - intros q Hq. destruct (lookup_name q (names w)) as [j |]; [| reflexivity ].
    apply nth_error_replace_ne. congruence.
  - intros [h] o. unfold opened. cbn. intros Ho.
    destruct (nth_error (handles w) h) eqn:Hh; [| discriminate ].
    rewrite nth_error_app1, Hh by (apply nth_error_Some; congruence). exact Ho.
Qed.

Lemma replace_last {A} (l : list A) x y : replace (length l) x (l ++ [y]) = l ++ [x].
Proof. induction l; cbn; f_equal; auto. Qed.

(** A file with contents has a number, and they are that file's. *)
Lemma contents_file w path c :
  contents w path = Some c ->
  exists i, file_at w path = Some i /\ i < length (files w) /\ nth i (files w) [] = c.
Proof.
  unfold contents. destruct (file_at w path) as [i |]; [| discriminate ]. intros Hc. exists i.
  repeat split; [ apply nth_error_Some; congruence | apply nth_error_nth, Hc ].
Qed.

(** [open_for_editing] on a file that is there: a new handle, at its start. *)
Lemma open_in_there path i w :
  file_at w path = Some i ->
  let o := {| opened_file := i; cursor := 0; opened_for := Editing |} in
  let w1 := {| names := names w; files := files w; handles := handles w ++ [Some o] |} in
  open_in path Editing w = (w1, Some (next_handle w)) /\ opened w1 (next_handle w) = Some o.
Proof.
  intros Hi. unfold open_in. rewrite Hi. split; [ reflexivity |].
  unfold opened, next_handle. cbn. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.

Section Rewriting.
Context {E : Type -> Type} `{Modelled E}.
Context `{fileHandleE -< E} `{!Performs fileHandleE E} `{fileSystemE -< E} `{!Performs fileSystemE E}.

(** [insert_into_file path n s] puts the bytes of [s] before the byte numbered
    [n], and changes nothing else. *)
Theorem insert_into_file_correct path n s w c :
  contents w path = Some c -> Forall char63_valid c ->
  nat_of n <= length c -> (Z.of_nat (length c + length (to_list s)) < Uint63.wB)%Z ->
  spec (insert_into_file path n s) w (fun w' inserted =>
    inserted = true /\ only_changes path (insert (nat_of n) (to_list s) c) w w').
Proof.
  intros Hc Hvalid Hn Hsize. destruct (contents_file _ _ _ Hc) as (i & Hi & Hlt & Hci).
  unfold insert_into_file. apply spec_bind, spec_open_for_editing.
  destruct (open_in_there path i w Hi) as [-> Ho]. set (o := {| opened_file := i |}) in *.
  set (w1 := {| names := names w |}) in *. set (f := next_handle w) in *. cbn beta iota.
  apply spec_bind. eapply spec_file_length; [ exact Ho |].
  change (contents_of w1 (opened_file o)) with (nth i (files w) []). rewrite Hci.
  apply spec_bind. eapply spec_weaken;
    [| apply (spec_move_up f w1 o c Ho eq_refl Hlt Hci Hvalid); [ exact Hn | rewrite nat_of_length; exact Hsize ] ].
  intros w' moved (-> & c' & -> & Hfirst & Hskip). cbn beta iota.
  apply spec_bind. eapply spec_write_bytes_at; [ rewrite opened_set_contents; exact Ho | reflexivity |].
  rewrite contents_of_set_eq, set_contents_twice by exact Hlt.
  apply spec_bind, spec_close_file, spec_ret. split; [ reflexivity |].
  replace (overwrite _ _ _) with (insert (nat_of n) (to_list s) c).
  - unfold set_opened, set_contents, f, next_handle. cbn. rewrite replace_last.
    apply only_changes_reopened; [ exact Hi | exact Hlt ].
  - rewrite nat_of_length in Hskip. unfold insert. destruct (to_list s) as [| b l] eqn:Hs.
    + cbn [app overwrite length] in *. rewrite Nat.add_0_r in Hskip.
      rewrite <- Hfirst, <- Hskip, !firstn_skipn. reflexivity.
    + unfold char63 in *. rewrite overwrite_nonempty, Hskip, resized_shorter, Hfirst; [ reflexivity | | discriminate ].
      apply (f_equal (@List.length int)) in Hfirst. rewrite !length_firstn in Hfirst. lia.
Qed.

(** [delete_from_file path n count] deletes the [count] bytes from the one
    numbered [n], or as many as there are, and changes nothing else. *)
Theorem delete_from_file_correct path n count w c :
  contents w path = Some c -> Forall char63_valid c -> (Z.of_nat (length c) < Uint63.wB)%Z ->
  spec (delete_from_file path n count) w (fun w' deleted =>
    deleted = true /\ only_changes path (delete (nat_of n) (nat_of count) c) w w').
Proof.
  intros Hc Hvalid Hsize. destruct (contents_file _ _ _ Hc) as (i & Hi & Hlt & Hci).
  assert (Hlen : nat_of (int_of (length c)) = length c) by (apply nat_of_int_of; exact Hsize).
  unfold delete_from_file. apply spec_bind, spec_open_for_editing.
  destruct (open_in_there path i w Hi) as [-> Ho]. set (o := {| opened_file := i |}) in *.
  set (w1 := {| names := names w |}) in *. set (f := next_handle w) in *. cbn beta iota.
  apply spec_bind. eapply spec_file_length; [ exact Ho |].
  change (contents_of w1 (opened_file o)) with (nth i (files w) []). rewrite Hci.
  rewrite leb_nat, Hlen. destruct (Nat.leb_spec (length c) (nat_of n)) as [Hpast | Hn].
  { apply spec_bind, spec_close_file, spec_ret. split; [ reflexivity |].
    replace (delete _ _ c) with c by (unfold delete; rewrite firstn_all2, skipn_all2, app_nil_r by lia; reflexivity).
    replace (set_opened f None w1) with
      {| names := names w; files := replace i c (files w); handles := handles w ++ [None] |}.
    - apply only_changes_reopened; [ exact Hi | exact Hlt ].
    - unfold set_opened, f, next_handle, w1. cbn. rewrite replace_last. f_equal.
      apply replace_same. rewrite <- Hci. apply nth_error_nth', Hlt. }
  set (gap := if PrimInt63.leb _ _ then _ else _).
  assert (Hgap : nat_of gap = Nat.min (nat_of count) (length c - nat_of n)).
  { unfold gap. rewrite leb_nat, nat_of_sub, Hlen by lia.
    destruct (Nat.leb_spec (length c - nat_of n) (nat_of count)); [ rewrite nat_of_sub |]; lia. }
  clearbody gap. cbv zeta.
  apply spec_bind. eapply spec_weaken;
    [| apply (spec_move_down f w1 o c Ho eq_refl Hlt Hci Hvalid); [ lia | exact Hsize ] ].
  intros w' moved (-> & c' & -> & Hfirst & _ & Hlen'). cbn beta iota.
  apply spec_bind, spec_close_file. apply (spec_perform (ResizeFile path _)).
  unfold set_opened, set_contents, f, next_handle. cbn. rewrite replace_last.
  unfold file_at in *. cbn. rewrite Hi. split; [ reflexivity |].
  unfold set_contents, contents_of. cbn. rewrite replace_replace.
  replace (resized _ _) with (delete (nat_of n) (nat_of count) c).
  - apply only_changes_reopened; [ exact Hi | exact Hlt ].
  - rewrite (nth_error_nth (replace i c' (files w)) i [] (nth_error_replace_eq (files w) i c' Hlt)).
    rewrite nat_of_sub, Hlen, resized_shorter, Hfirst by lia. unfold delete, slice. f_equal.
    rewrite firstn_all2 by (rewrite length_skipn; lia).
    destruct (Nat.le_gt_cases (nat_of count) (length c - nat_of n)) as [Hle | Hgt].
    + f_equal. lia.
    + rewrite !skipn_all2 by lia. reflexivity.
Qed.

End Rewriting.
