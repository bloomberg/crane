(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Programs with several effects, proved correct in the world that has them
    all ([Model.System]) by the rules and theorems of each. *)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List ZArith Uint63 PString Lia.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree.
From Crane Require Import Mapping.Std.IO Mapping.Std.Args Mapping.Std.File Mapping.Std.Clock Mapping.Std.Thread.
From Crane Require Model.System Model.Args Model.Console Model.Clock Model.File Model.FileSpec.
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
Import SystemModelTest Model.System.

(** [insert_into_file_correct] is about files alone; here it is one step of a
    program that also reads its arguments and prints. *)
Theorem add_header_correct path header c w :
  Model.Args.arguments (command_line w) = [path; header] ->
  Model.File.contents (disk w) path = Some c -> Forall char63_valid c ->
  (Z.of_nat (length c + length (to_list header)) < Uint63.wB)%Z ->
  spec add_header w (fun w' _ =>
    Model.FileSpec.only_changes path (to_list header ++ c) (disk w) (disk w') /\
    Model.Console.output (console w') = Model.Console.output (console w) ++ to_list "added" ++ [10%uint63]).
Proof.
  intros Harguments Hc Hvalid Hsize.
  apply spec_bind, (spec_at command_line), Model.Args.spec_get_arguments. rewrite Harguments.
  apply spec_bind, (spec_at disk). eapply spec_weaken; [| apply (Model.FileSpec.insert_into_file_correct _ _ _ _ c Hc Hvalid) ].
  - intros disk' added [-> Honly]. apply (spec_at console), Model.Console.spec_print_endline. split; [ exact Honly | reflexivity ].
  - apply Nat.le_0_l.
  - exact Hsize.
Qed.

Theorem slow_echo_correct delay line rest w :
  Model.Console.input (console w) = to_list line ++ 10%uint63 :: rest -> ~ In 10%uint63 (to_list line) ->
  spec (slow_echo delay) w (fun w' _ =>
    (Model.Clock.steady (clock w) + Uint63.to_Z delay <= Model.Clock.steady (clock w'))%Z /\
    Model.Console.output (console w') = Model.Console.output (console w) ++ to_list line ++ [10%uint63]).
Proof.
  intros Hinput Hline.
  apply spec_bind, (spec_at console). eapply Model.Console.spec_get_this_line; [ exact Hinput | exact Hline |].
  apply spec_bind, (spec_at clock), Model.Clock.spec_sleep. intros c1 H1.
  apply spec_bind, (spec_at console), Model.Console.spec_print_endline.
  apply (spec_at clock), Model.Clock.spec_steady_now. intros c2 H2. cbn in *. split; [ lia | reflexivity ].
Qed.
End Proofs.

Crane Extraction "system_model" SystemModelTest.
