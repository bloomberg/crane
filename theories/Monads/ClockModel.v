(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   A pure model of time, to prove programs that measure it or wait correct:
   the events of [clockE] ([ClockDefs.v]) and [sleep] ([ThreadDefs.v]).
   [Model.v] runs a program in it.

   Time goes on by itself: before each event as much of it passes as the
   [world] pleases, none or a year.  [sleep] takes at least as long as it is
   asked to.  The steady clock never goes back; the system's is what somebody
   sets it to, at any time, so there is nothing to prove of it, and a program
   that measures has to use the steady one.

   What the model leaves out: a clock past the greatest [int], after 292
   million years, stays there.  And there are no threads in it, so [join] has
   no answer.

   Not extracted.
*)
From Corelib Require Import PrimInt63.
From Stdlib Require Import ZArith Uint63 Lia.
From Crane Require Import Monads.ITree Monads.ClockDefs Monads.ThreadDefs.
From Crane Require Export Monads.Model.
Local Open Scope Z_scope.

(** The milliseconds on the steady clock, those the system's is ahead of it;
    and for each event to come the time that passes before it, and how far the
    system's clock is then moved. *)
Record world : Set := {
  steady : Z;
  ahead : Z;
  passing : nat -> nat;
  moving : nat -> Z
}.

(** Both clocks at 0, and time standing still but for [sleep]. *)
Definition still : world := {| steady := 0; ahead := 0; passing := fun _ => O; moving := fun _ => 0 |}.

(** The time a clock at [t] shows. *)
Definition shown (t : Z) : int := Uint63.of_Z (Z.max 0 (Z.min t (Uint63.wB - 1))).

(** [w] at its next event, [d] milliseconds of sleep later. *)
Definition pass (d : Z) (w : world) : world :=
  {| steady := steady w + Z.of_nat (passing w 0) + d; ahead := ahead w + moving w 0;
     passing := fun n => passing w (S n); moving := fun n => moving w (S n) |}.

Definition perform_clockE {T} (e : clockE T) (w : world) : world * T :=
  let w := pass 0 w in
  match e in clockE T return world * T with
  | SteadyNow => (w, shown (steady w))
  | SystemNow => (w, shown (steady w + ahead w))
  end.
#[export] Instance clockE_model : Modelled world clockE := total (@perform_clockE).

Definition perform_threadE {T} (e : threadE T) (w : world) : option (world * T) :=
  match e in threadE T return option (world * T) with
  | Sleep d => Some (pass (Uint63.to_Z d) w, tt)
  | Join _ => None
  end.
#[export] Instance threadE_model : Modelled world threadE := @perform_threadE.

(** * Rules *)

(** A clock shows the time, and later no less. *)
Lemma shown_spec t : Uint63.to_Z (shown t) = Z.max 0 (Z.min t (Uint63.wB - 1)).
Proof.
  unfold shown. rewrite Uint63.of_Z_spec. apply Z.mod_small. change Uint63.wB with 9223372036854775808. lia.
Qed.

Section Rules.
Context {E : Type -> Type} `{Modelled world E}.

(** The steady clock shows the time it then is, whenever that is. *)
Lemma spec_steady_now `{clockE -< E} `{!Performs world clockE E} w (Q : world -> int -> Prop) :
  (forall w', steady w <= steady w' -> Q w' (shown (steady w'))) -> spec steady_now w Q.
Proof. intros HQ. apply (spec_perform SteadyNow). apply HQ. cbn. lia. Qed.

(** The system's clock shows anything. *)
Lemma spec_system_now `{clockE -< E} `{!Performs world clockE E} w (Q : world -> int -> Prop) :
  (forall w' t, steady w <= steady w' -> Q w' t) -> spec system_now w Q.
Proof. intros HQ. apply (spec_perform SystemNow). apply HQ. cbn. lia. Qed.

(** It is [d] milliseconds later at least. *)
Lemma spec_sleep `{threadE -< E} `{!Performs world threadE E} d w (Q : world -> unit -> Prop) :
  (forall w', steady w + Uint63.to_Z d <= steady w' -> Q w' tt) -> spec (sleep d) w Q.
Proof. intros HQ. apply (spec_perform (Sleep d)). apply HQ. cbn. lia. Qed.

End Rules.
