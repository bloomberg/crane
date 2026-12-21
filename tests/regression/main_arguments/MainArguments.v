(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Program arguments ([Mapping.Std.Args]): a top-level [main] that asks for them
    is given a C++ [main] that records them.  And what it prints is proved, for
    every command line. *)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List PString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO Mapping.Std.Args.
From Crane Require Model.Args Model.Console.
Import ListNotations ITreeNotations.
Local Open Scope itree_scope.
Set Crane Loopify.

Module Echo.

(** Each of [l] on a line, in brackets, so that an empty one shows. *)
Fixpoint print_all (l : list string) : itree (argsE +' consoleE) unit :=
  match l with
  | [] => Ret tt
  | s :: l => print "[" ;; print s ;; print_endline "]" ;; print_all l
  end%pstring.

End Echo.
Import Echo.

Definition main : itree (argsE +' consoleE) unit :=
  arguments <- get_arguments ;;
  print_all arguments.

Module Proofs.
Import (hints) Model.Args Model.Console.
Import Model.Base.

Definition line (s : string) : bytes := to_list "[" ++ to_list s ++ to_list "]" ++ [10%uint63].

Lemma print_all_correct l : forall w : Model.Args.world * Model.Console.world,
  spec (print_all l) w (fun w' _ =>
    Model.Console.output (snd w') = Model.Console.output (snd w) ++ flat_map line l).
Proof.
  induction l as [| s l IH]; intros w.
  - apply spec_ret. cbn. now rewrite app_nil_r.
  - do 3 (apply spec_bind, spec_perform; cbn -[to_list]). eapply spec_weaken; [| apply IH ].
    intros w' _ ->. cbn -[to_list]. unfold line. now rewrite <- !app_assoc.
Qed.

(** [main] prints its arguments, and nothing else. *)
Theorem main_correct (w : Model.Args.world * Model.Console.world) :
  spec main w (fun w' _ =>
    Model.Console.output (snd w') = Model.Console.output (snd w) ++ flat_map line (Model.Args.arguments (fst w))).
Proof. apply spec_bind, spec_perform. cbn -[to_list]. destruct w. apply print_all_correct. Qed.
End Proofs.

Crane Extraction "main_arguments" Echo main.
