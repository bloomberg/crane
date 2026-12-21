(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Programs with several effects, proved correct in the world that has them
    all ([Monads.SystemModel]) by the rules and theorems of each. *)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString Lia.
From Crane Require Import Mapping.Std Mapping.NatInt Monads.ITree.
From Crane Require Import Monads.IO Monads.Args Monads.File Monads.Clock Monads.Thread.
From Crane Require Monads.SystemModel Monads.ArgsModel Monads.ConsoleModel Monads.ClockModel Monads.FileModel Monads.FileSpec.
Import ListNotations ITreeNotations.
Local Abbreviation length := List.length.
Local Open Scope itree_scope.

Module SystemModelTest.

(** Put the second argument before the text of the file that the first
    names, and say whether that was done. *)
Definition add_header : itree (argsE +' (consoleE +' fileHandleE)) unit :=
  arguments <- get_arguments ;;
  match arguments with
  | [path; header] =>
    added <- insert_into_file path 0 header ;;
    print_endline (if added : bool then "added" else "no such file")
  | _ => print_endline "usage: path header"
  end%pstring.

(** Print a line of the input, [delay] milliseconds later. *)
Definition slow_echo (delay : int) : itree (threadE +' (consoleE +' clockE)) int :=
  line <- get_line ;;
  sleep delay ;;
  print_endline line ;;
  steady_now.

End SystemModelTest.

Module Proofs.
Import SystemModelTest SystemModel.

(** [insert_into_file_correct] is about files alone; here it is one step of a
    program that also reads its arguments and prints. *)
Theorem add_header_correct path header c w :
  ArgsModel.arguments (command_line w) = [path; header] ->
  FileModel.contents (disk w) path = Some c -> Forall char63_valid c ->
  (Z.of_nat (length c + length (to_list header)) < Uint63.wB)%Z ->
  spec add_header w (fun w' _ =>
    FileSpec.only_changes path (to_list header ++ c) (disk w) (disk w') /\
    ConsoleModel.output (console w') = ConsoleModel.output (console w) ++ to_list "added" ++ [10%uint63]).
Proof.
  intros Harguments Hc Hvalid Hsize.
  apply spec_bind, (spec_at command_line), ArgsModel.spec_get_arguments. rewrite Harguments.
  apply spec_bind, (spec_at disk). eapply spec_weaken; [| apply (FileSpec.insert_into_file_correct _ _ _ _ c Hc Hvalid) ].
  - intros disk' added [-> Honly]. apply (spec_at console), ConsoleModel.spec_print_endline. split; [ exact Honly | reflexivity ].
  - apply Nat.le_0_l.
  - exact Hsize.
Qed.

Theorem slow_echo_correct delay line rest w :
  ConsoleModel.input (console w) = to_list line ++ 10%uint63 :: rest -> ~ In 10%uint63 (to_list line) ->
  spec (slow_echo delay) w (fun w' _ =>
    (ClockModel.steady (clock w) + Uint63.to_Z delay <= ClockModel.steady (clock w'))%Z /\
    ConsoleModel.output (console w') = ConsoleModel.output (console w) ++ to_list line ++ [10%uint63]).
Proof.
  intros Hinput Hline.
  apply spec_bind, (spec_at console). eapply ConsoleModel.spec_get_this_line; [ exact Hinput | exact Hline |].
  apply spec_bind, (spec_at clock), ClockModel.spec_sleep. intros c1 H1.
  apply spec_bind, (spec_at console), ConsoleModel.spec_print_endline.
  apply (spec_at clock), ClockModel.spec_steady_now. intros c2 H2. cbn in *. split; [ lia | reflexivity ].
Qed.
End Proofs.

Crane Extraction "system_model" SystemModelTest.
