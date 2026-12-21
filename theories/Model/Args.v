(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   A pure model of program arguments: the events of [argsE] ([Effect/Args.v]) on
   a [world] that is the command line, which nothing changes.  [Model/Spec.v] runs
   a program in it, and a theorem about every world is one about every command
   line.

   Not extracted.
*)
From Corelib Require Import PrimString.
From Crane Require Import Monad.ITree Effect.Args.
From Crane Require Export Model.Base.

(** The program's name and its arguments. *)
Record world : Set := { name : string; arguments : list string }.

Definition perform_argsE {T} (e : argsE T) (w : world) : world * T :=
  match e in argsE T return world * T with
  | GetArguments => (w, arguments w)
  | ProgramName => (w, name w)
  end.
#[export] Instance argsE_model : Modelled world argsE := total (@perform_argsE).

(** * Rules *)

Section Rules.
Context {E : Type -> Type} `{Modelled world E} `{argsE -< E} `{!Performs world argsE E}.

Lemma spec_get_arguments w (Q : world -> list string -> Prop) : Q w (arguments w) -> spec get_arguments w Q.
Proof. exact (spec_perform GetArguments w Q). Qed.

Lemma spec_program_name w (Q : world -> string -> Prop) : Q w (name w) -> spec program_name w Q.
Proof. exact (spec_perform ProgramName w Q). Qed.

End Rules.
