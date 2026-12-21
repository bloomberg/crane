(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** The operations that say whether they could, whose names start with [try_]:
    programs that tell a failure from an empty answer, proved correct in the
    models and run where the operations do fail. *)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString Lia.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree.
From Crane Require Import Mapping.Std.IO Mapping.Std.Env Mapping.Std.Dir Mapping.Std.Path Mapping.Std.TempFile.
From Crane Require Model.Base Model.Console Model.Env Model.Dir Model.DirSpec Model.System.
Import ListNotations ITreeNotations.
Local Abbreviation length := List.length.
Local Open Scope itree_scope.
Local Open Scope pstring_scope.
Set Crane Loopify.

Module FailuresTest.

(** Print every line of the input, the empty ones too. *)
Definition copy_lines : itree consoleE unit :=
  ITree.iter (fun _ : unit =>
    line <- try_get_line ;;
    match line with
    | Some s => print_endline s ;; Ret (inl tt)
    | None => Ret (inr tt)
    end) tt.

(** Print the file at [path], or that it cannot be read. *)
Definition show (path : string) : itree (consoleE +' fileE) bool :=
  contents <- try_read path ;;
  match contents with
  | Some s => print s ;; Ret true
  | None => print_endline "cannot read it" ;; Ret false
  end.

(** Put [s] in the file at [path], and say whether it can be read there. *)
Definition save (path s : string) : itree fileE bool :=
  saved <- try_write_file path s ;;
  if saved : bool then
    seen <- try_read path ;;
    Ret (match seen with Some t => match PrimString.compare s t with Eq => true | _ => false end | None => false end)
  else Ret false.

(** Each by itself. *)
Definition read_it (path : string) : itree fileE (option string) := try_read path.
Definition length_of (path : string) : itree fileE (option int) :=
  s <- try_read path ;; Ret (option_map PrimString.length s).
Definition write_it (path s : string) : itree fileE bool := try_write_file path s.
Definition append_it (path s : string) : itree fileE bool := try_append_file path s.
Definition remove_it (path : string) : itree fileE bool := try_remove_file path.
Definition how_many (path : string) : itree dirE (option nat) :=
  l <- try_list_directory path ;; Ret (option_map (@List.length string) l).
Definition here : itree dirE (option string) := try_current_path.
Definition find_it (path : string) : itree pathE (option string) := try_canonical path.
Definition from_here (path : string) : itree pathE (option string) := try_relative path.
Definition from_root (path : string) : itree pathE (option string) := try_absolute path.
Definition set_it (name value : string) : itree envE bool := try_set_env name value.
Definition unset_it (name : string) : itree envE bool := try_unset_env name.
Definition new_file (prefix : string) : itree tempFileE (option string) := try_create_temp_file prefix.
Definition new_folder (prefix : string) : itree tempFileE (option string) := try_create_temp_dir prefix.

(** The answers left aside. *)
Definition careless (path : string) : itree (consoleE +' fileE) unit :=
  try_get_line ;; try_write_file path "x" ;; try_append_file path "y" ;; try_read path ;; try_remove_file path ;; Ret tt.

End FailuresTest.

(** * Proofs *)
Module Proofs.
Import FailuresTest Model.Base.
#[local] Arguments to_list : simpl never.

Module Console.
Import Model.Console.

Definition line (s : string) : bytes := (to_list s ++ [10%uint63])%list.

(** [copy_lines] prints all lines, which [parrot] of [effect_models] cannot
    do with [get_line]. *)
Theorem copy_lines_correct l w :
  Forall (fun s => ~ In 10%uint63 (to_list s)) l ->
  input w = flat_map line l ->
  spec copy_lines w (fun w' _ =>
    w' = {| input := []; output := (output w ++ flat_map line l)%list |}).
Proof.
  intros Hl Hw.
  apply (spec_iter_within _ (fun n _ w' => exists done todo, l = (done ++ todo)%list /\ n = length todo /\
      w' = {| input := flat_map line todo;
              output := (output w ++ flat_map line done)%list |}))
    with (n := length l).
  2: { exists [], l. destruct w. cbn in *. rewrite app_nil_r, Hw. auto. }
  intros n _ w1 (done & todo & -> & -> & ->). apply spec_bind. destruct todo as [| s todo].
  - apply spec_try_get_line. cbn. apply spec_ret. now rewrite app_nil_r.
  - apply Forall_app in Hl. destruct Hl as [_ Hs%Forall_inv].
    eapply (spec_try_get_this_line s (flat_map line todo)); [| exact Hs |].
    { cbn. unfold line at 1. now rewrite <- app_assoc. }
    apply spec_bind, spec_print_endline, spec_ret. exists (length todo). split; [ apply le_n |].
    exists (done ++ [s])%list, todo. rewrite <- app_assoc. repeat split.
    unfold wrote, set_input. cbn. rewrite flat_map_app. cbn. rewrite app_nil_r.
    now rewrite <- app_assoc.
Qed.

End Console.

Module Files.
Import Model.Dir Model.DirSpec.

(** [save] is right about whether the file has [s]. *)
Theorem save_correct path s w :
  (forall p i, lookup_name p (names w) = Some i -> i < length (files w)) ->
  spec (save path s) w (fun w' saved =>
    saved = can_write w path /\ (saved = true -> contents w' path = Some (to_list s))).
Proof.
  intros Hw. apply spec_bind, spec_try_write_file.
  destruct (can_write w path) eqn:Hcan; [| now apply spec_ret ].
  pose proof (contents_put_file path (to_list s) w Hcan Hw) as Hc.
  apply spec_bind, spec_try_read, spec_ret. split; [| intros _; exact Hc ].
  unfold whole_file. rewrite Hc, length_to_list, of_to_list.
  destruct (Z.leb_spec (Uint63.to_Z (PrimString.length s)) (Uint63.to_Z PrimString.max_length)) as [_ | Hlong].
  - now rewrite compare_refl.
  - pose proof (valid_length s). lia.
Qed.
End Files.
End Proofs.

Crane Extraction "failures" FailuresTest.
