(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   A pure model of the environment variables: the events of [envE]
   ([Effect/Env.v]) on a [world] that lists them with their values.  [Model/Spec.v]
   runs a program in it.

   What the model leaves out: a name or a value with a zero byte ends there.
   It promises nothing of a name that is empty or has an equals sign, which
   cannot be a variable's and which systems treat differently, but that
   [try_set_env] and [try_unset_env] refuse it; nor of a value that starts with
   one.

   Not extracted.
*)
From Corelib Require Import PrimInt63 PrimString.
From Stdlib Require Import List PString.
From Crane Require Import Monad.ITree Effect.Env.
From Crane Require Export Model.Base.
Import ListNotations.

(** The variables and their values. *)
Definition world : Set := list (string * string).

Definition same_string (a b : string) : bool := match PrimString.compare a b with Eq => true | _ => false end.

Fixpoint value_of (name : string) (w : world) : option string :=
  match w with
  | [] => None
  | (n, v) :: w => if same_string name n then Some v else value_of name w
  end.
Definition without (name : string) (w : world) : world :=
  filter (fun nv => negb (same_string name (fst nv))) w.
Definition with_value (name value : string) (w : world) : world := (name, value) :: without name w.

(** Whether [name] can be a variable's. *)
Definition is_name (name : string) : bool :=
  match to_list name with [] => false | c => negb (existsb (PrimInt63.eqb 61) c) end.
Definition is_value (value : string) : bool :=
  match to_list value with b :: _ => negb (PrimInt63.eqb b 61) | [] => true end.

Definition perform_envE {T} (e : envE T) (w : world) : world * T :=
  match e in envE T return world * T with
  | GetEnv name => (w, value_of name w)
  | SetEnv name value => (with_value name value w, tt)
  | UnsetEnv name => (without name w, tt)
  | TrySetEnv name value => if is_name name then (with_value name value w, true) else (w, false)
  | TryUnsetEnv name => if is_name name then (without name w, true) else (w, false)
  end.
Definition promised_envE {T} (e : envE T) (w : world) : bool :=
  match e with
  | GetEnv name | UnsetEnv name => is_name name
  | SetEnv name value => is_name name && is_value value
  | TrySetEnv name value => negb (is_name name) || is_value value
  | TryUnsetEnv name => true
  end.
#[export] Instance envE_model : Modelled world envE := promised (@promised_envE) (@perform_envE).

(** * Rules *)

Lemma same_string_spec a b : same_string a b = true <-> a = b.
Proof.
  unfold same_string. pose proof (compare_eq_correct a b) as Heq. split.
  - destruct (PrimString.compare a b); intros; try discriminate. now apply Heq.
  - intros ->. now rewrite compare_refl.
Qed.

Lemma value_without n name w : value_of n (without name w) = if same_string name n then None else value_of n w.
Proof.
  unfold without. induction w as [| [m v] w IH]; cbn; [ now destruct same_string |].
  destruct (same_string name m) eqn:Hm; cbn.
  - apply same_string_spec in Hm. subst m. rewrite IH.
    destruct (same_string name n) eqn:Hn; [ reflexivity |].
    destruct (same_string n name) eqn:Hn'; [| reflexivity ].
    apply same_string_spec in Hn'. subst n. rewrite (proj2 (same_string_spec name name) eq_refl) in Hn. discriminate.
  - destruct (same_string n m) eqn:Hnm; [| exact IH ]. apply same_string_spec in Hnm. subst m. now rewrite Hm.
Qed.

(** A variable has the value it was given, and the others theirs. *)
Lemma value_with n name value w :
  value_of n (with_value name value w) = if same_string name n then Some value else value_of n w.
Proof.
  unfold with_value. cbn. rewrite value_without. destruct (same_string n name) eqn:Hn.
  - apply same_string_spec in Hn. subst n. now rewrite (proj2 (same_string_spec name name) eq_refl).
  - destruct (same_string name n) eqn:Hn'; [| reflexivity ].
    apply same_string_spec in Hn'. subst n. rewrite (proj2 (same_string_spec name name) eq_refl) in Hn. discriminate.
Qed.

Section Rules.
Context {E : Type -> Type} `{Modelled world E} `{envE -< E} `{!Performs world envE E}.

Lemma spec_get_env name w (Q : world -> option string -> Prop) :
  is_name name = true -> Q w (value_of name w) -> spec (get_env name) w Q.
Proof.
  intros Hn HQ. apply (spec_perform (GetEnv name)). unfold perform, envE_model, promised. cbn. now rewrite Hn.
Qed.

Lemma spec_set_env name value w (Q : world -> unit -> Prop) :
  is_name name = true -> is_value value = true -> Q (with_value name value w) tt -> spec (set_env name value) w Q.
Proof.
  intros Hn Hv HQ. apply (spec_perform (SetEnv name value)). unfold perform, envE_model, promised. cbn. now rewrite Hn, Hv.
Qed.

Lemma spec_unset_env name w (Q : world -> unit -> Prop) :
  is_name name = true -> Q (without name w) tt -> spec (unset_env name) w Q.
Proof.
  intros Hn HQ. apply (spec_perform (UnsetEnv name)). unfold perform, envE_model, promised. cbn. now rewrite Hn.
Qed.

Lemma spec_try_set_env name value w (Q : world -> bool -> Prop) :
  is_value value = true -> (if is_name name then Q (with_value name value w) true else Q w false) ->
  spec (try_set_env name value) w Q.
Proof.
  intros Hv HQ. apply (spec_perform (TrySetEnv name value)). unfold perform, envE_model, promised. cbn.
  rewrite Hv, Bool.orb_true_r. now destruct (is_name name).
Qed.

Lemma spec_try_unset_env name w (Q : world -> bool -> Prop) :
  (if is_name name then Q (without name w) true else Q w false) -> spec (try_unset_env name) w Q.
Proof.
  intros HQ. apply (spec_perform (TryUnsetEnv name)). unfold perform, envE_model, promised. cbn.
  now destruct (is_name name).
Qed.

End Rules.
