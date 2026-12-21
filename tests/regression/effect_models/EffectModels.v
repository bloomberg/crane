(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Programs proved correct in the models of the console, the clock, the
    environment, and folders ([Model.Console] and its kin), and extracted
    to be compared with what the proofs say. *)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString Lia.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree.
From Crane Require Import Mapping.Std.IO Mapping.Std.Clock Mapping.Std.Thread Mapping.Std.Env Mapping.Std.Dir Mapping.Std.TempFile.
From Crane Require Model.Base Model.Console Model.Clock Model.Env Model.Dir Model.DirSpec.
Import ListNotations ITreeNotations.
Local Abbreviation length := List.length.
Local Open Scope itree_scope.
Set Crane Loopify.

Module EffectModels.

(** * Programs *)

(** Print lines back until an empty one, or the end. *)
Definition parrot : itree consoleE unit :=
  ITree.iter (fun _ : unit =>
    line <- get_line ;;
    if PrimInt63.eqb (PrimString.length line) 0 then Ret (inr tt)
    else print_endline line ;; Ret (inl tt)) tt.

(** Sleep until the steady clock shows [deadline], ten milliseconds at a
    time, and answer with what it shows. *)
Definition wait_until (deadline : int) : itree (clockE +' threadE) int :=
  ITree.iter (fun _ : unit =>
    t <- steady_now ;;
    if PrimInt63.leb deadline t then Ret (inr t) else sleep 10 ;; Ret (inl tt)) tt.

(** Do [act] with [name] set to [value], and put it back as it was. *)
Definition with_env {A} (name value : string) (act : unit -> itree envE A) : itree envE A :=
  before <- get_env name ;;
  set_env name value ;;
  a <- act tt ;;
  match before with
  | Some v => set_env name v
  | None => unset_env name
  end ;;
  Ret a.
Definition home_as (value : string) : itree envE (option string) :=
  with_env "CRANE_HOME" value (fun _ => get_env "CRANE_HOME").

(** A file in a folder of its own: whether it is there, before that is
    removed with all in it. *)
Definition scratch (content : string) : itree (tempFileE +' (fileE +' dirE)) bool :=
  dir <- create_temp_dir "crane" ;;
  write_file (PrimString.cat dir (PrimString.cat "/" "note")) content ;;
  there <- file_exists (PrimString.cat dir (PrimString.cat "/" "note")) ;;
  remove_directory dir ;;
  Ret there.

End EffectModels.

(** * Proofs *)
Module Proofs.
Import EffectModels Model.Base.

(** ** Console *)
Module Console.
Import Model.Console.

Definition line (s : string) : bytes := to_list s ++ [10%uint63].

(** [parrot] prints the lines before the first that is empty, and reads no
    further. *)
Theorem parrot_correct l rest w :
  Forall (fun s => ~ In 10%uint63 (to_list s) /\ to_list s <> []) l ->
  input w = flat_map line l ++ 10%uint63 :: rest ->
  spec parrot w (fun w' _ => w' = {| input := rest; output := output w ++ flat_map line l |}).
Proof.
  intros Hl Hw.
  apply (spec_iter_within _ (fun n _ w' => exists done todo, l = done ++ todo /\ n = length todo /\
      w' = {| input := flat_map line todo ++ 10%uint63 :: rest; output := output w ++ flat_map line done |}))
    with (n := length l).
  2: { exists [], l. destruct w. cbn in *. rewrite app_nil_r, Hw. auto. }
  intros n _ w1 (done & todo & -> & -> & ->). apply spec_bind. destruct todo as [| s todo].
  - eapply (spec_get_this_line ""%pstring); [ reflexivity | intros [] |].
    apply spec_ret. cbn. now rewrite !app_nil_r.
  - apply Forall_app in Hl. destruct Hl as [_ Hs%Forall_inv]. destruct Hs as [Hnewline Hne].
    eapply (spec_get_this_line s (flat_map line todo ++ 10%uint63 :: rest)); [| exact Hnewline |].
    { cbn -[to_list]. unfold line at 1. rewrite <- !app_assoc. reflexivity. }
    replace (PrimInt63.eqb (PrimString.length s) 0) with false.
    2: { symmetry. apply Uint63.eqb_false_spec. intros Hz. apply Hne, length_zero_iff_nil.
         change int with char63 in *. rewrite <- nat_of_length, Hz. reflexivity. }
    apply spec_bind, spec_print_endline, spec_ret. exists (length todo). split; [ apply le_n |].
    exists (done ++ [s]), todo. rewrite <- app_assoc. repeat split.
    unfold wrote, set_input. cbn -[to_list]. rewrite flat_map_app. cbn -[to_list]. rewrite app_nil_r.
    now rewrite <- app_assoc.
Qed.
End Console.

(** ** Clock *)
Module Clock.
Import Model.Clock.

(** [wait_until] ends, and not before the deadline. *)
Theorem wait_until_correct deadline w :
  spec (wait_until deadline) w (fun w' t => (Uint63.to_Z deadline <= Uint63.to_Z t)%Z /\ (Uint63.to_Z t <= Z.max 0 (steady w'))%Z).
Proof.
  apply (spec_iter_within _ (fun n _ w' => n = Z.to_nat (Uint63.to_Z deadline - steady w'))) with (2 := eq_refl).
  intros n _ w1 ->. apply spec_bind, spec_steady_now. intros w2 H12.
  pose proof (shown_spec (steady w2)) as Hshown. destruct (PrimInt63.leb deadline _) eqn:Hle.
  - apply spec_ret. apply Uint63.leb_spec in Hle. split; [ exact Hle |]. rewrite Hshown. lia.
  - apply spec_bind, spec_sleep. intros w3 H23. apply spec_ret.
    eexists. split; [| reflexivity ]. change (Uint63.to_Z 10) with 10%Z in H23.
    assert (Hlt : (Uint63.to_Z (shown (steady w2)) < Uint63.to_Z deadline)%Z).
    { apply Z.lt_nge. intros Hge%Uint63.leb_spec. congruence. }
    pose proof (Uint63.to_Z_bounded deadline). rewrite Hshown in Hlt. lia.
Qed.
End Clock.

(** ** Environment *)
Module Env.
Import Model.Env.

(** The variable has the value meanwhile, and every one its own afterwards. *)
Theorem home_as_correct value w :
  is_value value = true -> (forall n v, value_of n w = Some v -> is_value v = true) ->
  spec (home_as value) w (fun w' seen => seen = Some value /\ forall n, value_of n w' = value_of n w).
Proof.
  intros Hvalue Hw. unfold home_as, with_env. set (name := "CRANE_HOME"%pstring).
  assert (Hname : is_name name = true) by reflexivity.
  apply spec_bind, spec_get_env; [ exact Hname |].
  apply spec_bind, spec_set_env; [ exact Hname | exact Hvalue |].
  apply spec_bind, spec_get_env; [ exact Hname |].
  rewrite value_with. replace (same_string name name) with true by reflexivity.
  apply spec_bind. destruct (value_of name w) as [v |] eqn:Hv.
  - apply spec_set_env; [ exact Hname | eapply Hw, Hv |]. apply spec_ret. split; [ reflexivity |].
    intros n. rewrite !value_with. destruct (same_string name n) eqn:Hn; [| reflexivity ].
    apply same_string_spec in Hn. now subst n.
  - apply spec_unset_env; [ exact Hname |]. apply spec_ret. split; [ reflexivity |].
    intros n. rewrite value_without, value_with. destruct (same_string name n) eqn:Hn; [| reflexivity ].
    apply same_string_spec in Hn. now subst n.
Qed.
End Env.

(** ** Folders *)
Module Dir.
Import Model.Dir Model.DirSpec.

Lemma lookup_name_none q i l : lookup_name q l = None -> ~ In (q, i) l.
Proof.
  induction l as [| [r j] l IH]; cbn; [ tauto |]. destruct (same_path q r) eqn:Hq; [ discriminate |].
  intros Hl [[= -> ->] | Hin]; [ now rewrite same_path_refl in Hq | now apply IH ].
Qed.

(** The file is there, and afterwards every file and folder is as it was:
    only the bytes of the removed one, which no path leads to, are more. *)
Theorem scratch_correct content w base :
  rooted w -> is_folder w (current (place w)) = true ->
  locate w (temporary (place w)) = Some base -> is_folder w base = true ->
  (Z.of_nat (length (to_list (temporary (place w))) + length (flat_map (fun n => n) (children w base)) + 40)
     <= Uint63.to_Z PrimString.max_length)%Z ->
  spec (scratch content) w (fun w' there => there = true /\
    names w' = names w /\ folders (place w') = folders (place w) /\ current (place w') = current (place w) /\
    files w' = files w ++ [to_list content]).
Proof.
  intros Hrooted Hcurrent Hbase Hfolder Hlength. unfold scratch. apply spec_bind.
  eapply spec_weaken; [| apply (create_temp_dir_correct "crane" w base Hbase Hfolder); cbn [to_list length] in *;
    change (length (to_list "crane")) with 5; lia ].
  intros w1 dir (p & Hnew & _ & Hdir & Hw1 & Hname & Hlen). change (length (to_list "crane")) with 5 in Hlen.
  assert (Hp : is_folder w1 p = true) by (subst w1; apply folder_in_spec; right; now left).
  assert (Hinside : forall q, within p q = true -> is_there w q = false).
  { intros q Hq. destruct (is_there w q) eqn:Hthere; [| reflexivity ].
    now rewrite (rooted_within w p q Hrooted Hq Hthere) in Hnew. }
  set (note := (to_list "note" :: p) : location).
  assert (Hnote : is_there w note = false) by (apply Hinside, within_spec; now exists [to_list "note"]).
  apply Bool.orb_false_iff in Hnote. destruct Hnote as [Hnofolder Hnofile].
  assert (Hpath : locate w1 (PrimString.cat dir (PrimString.cat "/" "note")) = Some note).
  { apply locate_entry; [ exact Hdir | exact Hp | | reflexivity | | now apply ends_with_name_last ].
    - intros Hin. assert (Hsome : existsb (fun b => PrimInt63.eqb b 47) (to_list "note") = true); [| discriminate Hsome ].
      apply existsb_exists. exists 47%uint63. split; [ exact Hin | reflexivity ].
    - change (length (to_list "note")) with 4. unfold char63 in *. lia. }
  assert (Hnofolder1 : is_folder w1 note = false).
  { destruct (is_folder w1 note) eqn:Hf; [| reflexivity ]. subst w1. apply folder_in_spec in Hf. cbn in Hf.
    destruct Hf as [[=] | [Hf | Hf]].
    - apply (f_equal (@length _)) in Hf. cbn in Hf. lia.
    - assert (is_folder w note = true) by (apply folder_in_spec; now right). congruence. }
  assert (Hnofile1 : lookup_name note (names w1) = None).
  { subst w1. cbn. now destruct (lookup_name note (names w)). }
  set (path := PrimString.cat dir _) in *.
  apply spec_bind, (spec_perform (WriteFile path content)). cbn -[to_list note path].
  assert (Hput : put_file path (to_list content) w1 = new_file note (to_list content) w1).
  { unfold put_file, file_at, add_file, room_at. now rewrite Hpath, Hnofile1, Hnofolder1. }
  rewrite Hput. set (w2 := new_file _ _ _).
  apply spec_bind, (spec_perform (FileExists path)). cbn -[to_list note path w2].
  replace (file_at w2 path) with (Some (length (files w1))).
  2: { unfold file_at. change (locate w2 path) with (locate w1 path). rewrite Hpath. cbn -[note]. now rewrite same_path_refl. }
  apply spec_bind. eapply spec_weaken; [| apply (remove_directory_correct dir w2 p) ].
  2: { exact Hdir. }
  2: { exact Hname. }
  2: { unfold keeps_current. change (locate w2 dir) with (locate w1 dir). rewrite Hdir.
       replace (within p (current (place w2))) with false; [ now rewrite Bool.andb_false_r |].
       symmetry. destruct (within p _) eqn:Hin; [| reflexivity ]. subst w2 w1. apply Hinside in Hin.
       apply Bool.orb_false_iff in Hin. destruct Hin as [Hin _]. cbn in Hin, Hcurrent. congruence. }
  intros w3 removed [_ ->]. apply spec_ret. split; [ reflexivity |]. subst w2 w1. cbn -[to_list note].
  assert (Hkeep : forall A (at_ : A -> location) l, (forall x, In x l -> is_there w (at_ x) = true) ->
      filter (fun x => negb (within p (at_ x))) l = l).
  { intros A at_ l Hl. apply forallb_filter_id, forallb_forall. intros x Hx. apply Hl in Hx.
    destruct (within p (at_ x)) eqn:Hin; [| reflexivity ]. now rewrite (Hinside _ Hin) in Hx. }
  assert (Hpnote : within p note = true) by (apply within_spec; now exists [to_list "note"]).
  assert (Hpp : within p p = true) by (apply within_spec; now exists []).
  rewrite Hpnote, Hpp. cbn [negb]. repeat split.
  - apply (Hkeep _ fst). intros [q i] Hq. unfold is_there. cbn. destruct (lookup_name q (names w)) eqn:Hl.
    + apply Bool.orb_true_r.
    + now apply (lookup_name_none q i) in Hl.
  - apply (Hkeep _ (fun q => q)). intros q Hq. apply Bool.orb_true_iff. left. apply folder_in_spec. now right.
Qed.
End Dir.
End Proofs.

Crane Extraction "effect_models" EffectModels.
