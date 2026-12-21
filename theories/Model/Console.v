(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   A pure model of the console, to prove what a program prints: the events of
   [consoleE] ([Effect/IO.v]) on a [world] holding what is still to be read and
   what was written.  [Model/Spec.v] runs a program in it.

   What the model leaves out: writing never fails, and a line is read as it is
   up to [PrimString.max_length] bytes.

   Not extracted.
*)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List PString.
From Crane Require Import Monad.ITree Effect.IO.
From Crane Require Export Model.Base.
Import ListNotations.

(** The bytes of standard input not yet read, and all those written to
    standard output. *)
Record world : Set := { input : bytes; output : bytes }.

(** Nothing printed yet, and these lines to read. *)
Definition with_lines (l : list string) : world :=
  {| input := flat_map (fun s => to_list s ++ [10%uint63]) l; output := [] |}.

Definition set_input (c : bytes) (w : world) : world := {| input := c; output := output w |}.
(** [w] with [c] written. *)
Definition wrote (c : bytes) (w : world) : world := {| input := input w; output := output w ++ c |}.

(** The bytes of [c] after its first newline. *)
Fixpoint after_line (c : bytes) : bytes :=
  match c with
  | [] => []
  | b :: c => if PrimInt63.eqb b 10 then c else after_line c
  end.

(** The end of the input reads as an empty line, or as [None]. *)
Definition perform_consoleE {T} (e : consoleE T) (w : world) : world * T :=
  match e in consoleE T return world * T with
  | Print s => (wrote (to_list s) w, tt)
  | PrintEndline s => (wrote (to_list s ++ [10%uint63]) w, tt)
  | GetLine => (set_input (after_line (input w)) w, of_list (first_line (input w)))
  | TryGetLine =>
    match input w with
    | [] => (w, None)
    | _ => (set_input (after_line (input w)) w, Some (of_list (first_line (input w))))
    end
  end.
#[export] Instance consoleE_model : Modelled world consoleE := total (@perform_consoleE).

(** * Rules *)

Section Rules.
Context {E : Type -> Type} `{Modelled world E} `{consoleE -< E} `{!Performs world consoleE E}.

Lemma spec_print s w (Q : world -> unit -> Prop) : Q (wrote (to_list s) w) tt -> spec (print s) w Q.
Proof. exact (spec_perform (Print s) w Q). Qed.

Lemma spec_print_endline s w (Q : world -> unit -> Prop) :
  Q (wrote (to_list s ++ [10%uint63]) w) tt -> spec (print_endline s) w Q.
Proof. exact (spec_perform (PrintEndline s) w Q). Qed.

Lemma spec_get_line w (Q : world -> string -> Prop) :
  Q (set_input (after_line (input w)) w) (of_list (first_line (input w))) -> spec get_line w Q.
Proof. exact (spec_perform GetLine w Q). Qed.

Lemma spec_try_get_line w (Q : world -> option string -> Prop) :
  match input w with
  | [] => Q w None
  | _ => Q (set_input (after_line (input w)) w) (Some (of_list (first_line (input w))))
  end -> spec try_get_line w Q.
Proof. intros HQ. apply (spec_perform TryGetLine). cbn. now destruct (input w). Qed.

(** The line [s] and its newline are all of a line. *)
Lemma line_split s rest :
  ~ In 10%uint63 (to_list s) ->
  first_line (to_list s ++ 10%uint63 :: rest) = to_list s /\ after_line (to_list s ++ 10%uint63 :: rest) = rest.
Proof.
  generalize (to_list s). clear s. induction l as [| b c IH]; intros Hc; [ now split |]. cbn.
  replace (PrimInt63.eqb b 10) with false.
  - destruct IH as [-> ->]; [ intros Hin; apply Hc; now right | now split ].
  - symmetry. apply Uint63.eqb_false_spec. intros ->. apply Hc. now left.
Qed.

(** Reading [s] where it is the next line. *)
Lemma spec_get_this_line s rest w (Q : world -> string -> Prop) :
  input w = to_list s ++ 10%uint63 :: rest -> ~ In 10%uint63 (to_list s) ->
  Q (set_input rest w) s -> spec get_line w Q.
Proof.
  intros Hinput Hline HQ. apply spec_get_line. rewrite Hinput.
  destruct (line_split s rest Hline) as [-> ->]. now rewrite of_to_list.
Qed.
Lemma spec_try_get_this_line s rest w (Q : world -> option string -> Prop) :
  input w = to_list s ++ 10%uint63 :: rest -> ~ In 10%uint63 (to_list s) ->
  Q (set_input rest w) (Some s) -> spec try_get_line w Q.
Proof.
  intros Hinput Hline HQ. apply spec_try_get_line. rewrite Hinput.
  destruct (line_split s rest Hline) as [-> ->]. rewrite of_to_list. now destruct (to_list s).
Qed.

End Rules.
