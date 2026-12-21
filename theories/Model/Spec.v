(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(**
   Pure models of effects, and proofs in them.

   A model of an event family [E] says what each event does to a world [W], an
   ordinary value: an instance of [Modelled W E].  [Model/File.v] has a world of
   files, [Model/Net.v] one of connections, [Model/STSpec.v] one of references and
   arrays; [Model/System.v] has all but the last in one.

   [run] interprets a program in a world, and [exec] computes what [run] says,
   so that a program can be tried out inside Rocq.

   [spec t w Q] says that [t], run in the world [w], ends in a world and with
   a result satisfying [Q].  It is the same for every effect.  A proof follows
   the program: [spec_bind] at a [;;], [spec_ret] at a [Ret], [spec_iter] at a
   loop, and at an operation its rule, or [spec_perform], which gives what the
   model computes.  A program that ends in a given world can also just be run,
   by [spec_exec].

   The rules of an effect are about its own world.  In a larger one that has
   it as a [Part], [spec_at] goes to that part, for one operation or for a whole
   program.

   Not extracted.
*)
From Stdlib Require Import Arith Lia Wf_nat.
From Paco Require Import paco.
From ITree Require Import ITree ITreeFacts Basics.Basics Events.State Events.StateFacts.
From Crane Require Import Monad.ITree.

(** * Models *)

(** What an event of the family [E] does to a world, and its answer; [None]
    where it waits for something that will never come, or where nothing is
    promised of it. *)
Class Modelled (W : Type) (E : Type -> Type) : Type :=
  perform : forall T : Type, E T -> W -> option (W * T).
Arguments perform {W E _ T} e w.

(** The model of events that never wait. *)
Definition total {W : Type} {E : Type -> Type} (h : forall T, E T -> W -> W * T) : Modelled W E :=
  fun T e w => Some (h T e w).

(** The model of events that do [h] where [foretold], and promise nothing
    elsewhere. *)
Definition promised {W : Type} {E : Type -> Type} (foretold : forall T, E T -> W -> bool) (h : forall T, E T -> W -> W * T)
  : Modelled W E :=
  fun T e w => if foretold T e w then Some (h T e w) else None.

(** The model that promises nothing of any event. *)
Definition nothing {W : Type} {E : Type -> Type} : Modelled W E := fun T e w => None.

(** An event of either of two families. *)
#[export] Instance sum_model {W : Type} {E F : Type -> Type} `{Modelled W E} `{Modelled W F} : Modelled W (E +' F) :=
  fun T e =>
    match e with
    | inl1 e => perform e
    | inr1 e => perform e
    end.

(** ** Worlds in worlds *)

(** The world [W] has a [V] in it, that [part] gives and [put] replaces. *)
Class Part {V W : Type} (part : W -> V) : Type := {
  put : V -> W -> W;
  part_put : forall v w, part (put v w) = v;
  put_part : forall w, put (part w) w = w;
  put_put : forall v v' w, put v (put v' w) = put v w
}.

(** Events on a part of the world, which leave the rest of it alone. *)
Definition at_part {V W : Type} (part : W -> V) `{!Part part} {E : Type -> Type} (M : Modelled V E) : Modelled W E :=
  fun T e w => option_map (fun r => (put (fst r) w, snd r)) (M T e (part w)).

(** Two worlds side by side. *)
#[export] Instance part_fst {V W : Type} : Part (@fst V W).
Proof. now refine {| put := fun v w => (v, snd w) |}; intros; try destruct w. Defined.
#[export] Instance part_snd {V W : Type} : Part (@snd V W).
Proof. now refine {| put := fun v w => (fst w, v) |}; intros; try destruct w. Defined.
#[export] Instance model_fst {V W : Type} {E : Type -> Type} `{M : Modelled V E} : Modelled (V * W) E | 10 := at_part fst M.
#[export] Instance model_snd {V W : Type} {E : Type -> Type} `{M : Modelled W E} : Modelled (V * W) E | 10 := at_part snd M.

Section Run.
Context {W : Type} {E : Type -> Type} `{Modelled W E}.

(** Events as computations on the world, with none left to perform: one that
    waits forever is a computation without end. *)
Definition handle_event : forall T, E T -> Monads.stateT W (itree void1) T :=
  fun T e w => match perform e w with Some r => ITreeDefinition.Ret r | None => ITree.spin end.

(** The program [t] in the world [w]: the world it leaves and its result, if
    it ends. *)
Definition run {A} (t : itree E A) (w : W) : itree void1 (W * A) := interp_state handle_event t w.

(** [run], computed: [None] if [t] takes more than [fuel] steps, or waits
    forever. *)
Fixpoint exec {A} (fuel : nat) (t : itree E A) (w : W) : option (W * A) :=
  match fuel with
  | O => None
  | S fuel =>
    match observe t with
    | RetF a => Some (w, a)
    | TauF t => exec fuel t w
    | VisF e k => match perform e w with Some (w, x) => exec fuel (k x) w | None => None end
    end
  end.

End Run.

(** An event of [D] does in a larger family [E] what it does in [D]. *)
Class Performs (W : Type) (D E : Type -> Type) `{D -< E} `{Modelled W D} `{Modelled W E} : Prop :=
  performs : forall T (e : D T) w, perform (subevent T e) w = perform e w.

#[export] Instance performs_id {W E} `{Modelled W E} : Performs W E E.
Proof. intros T e w. reflexivity. Qed.
#[export] Instance performs_inl {W D E F} `{Performs W D E} `{Modelled W F} : Performs W D (E +' F).
Proof. intros T e w. exact (@performs W D E _ _ _ _ T e w). Qed.
#[export] Instance performs_inr {W D E F} `{Performs W D F} `{Modelled W E} : Performs W D (E +' F).
Proof. intros T e w. exact (@performs W D F _ _ _ _ T e w). Qed.

(** * Rules for programs *)

Section Spec.
Context {W : Type} {E : Type -> Type} `{Modelled W E}.

(** [t], run in [w], ends in a world and with a result satisfying [Q]. *)
Definition spec {A} (t : itree E A) (w : W) (Q : W -> A -> Prop) : Prop :=
  exists w' a, run t w ≈ ITreeDefinition.Ret (w', a) /\ Q w' a.

(** A pure value leaves the world as it is. *)
Lemma spec_ret {A} (a : A) w (Q : W -> A -> Prop) : Q w a -> spec (Ret a) w Q.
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
Lemma spec_weaken {A} (t : itree E A) w (Q Q' : W -> A -> Prop) :
  (forall w' a, Q w' a -> Q' w' a) -> spec t w Q -> spec t w Q'.
Proof. intros HQ (w' & a & Ht & Ha). exists w', a. auto. Qed.

(** A program may be replaced by an equivalent one. *)
Lemma spec_eutt {A} (t t' : itree E A) w Q : t ≈ t' -> spec t' w Q -> spec t w Q.
Proof.
  intros Ht (w' & a & Hr & HQ). exists w', a. split; [| exact HQ ]. unfold run in *. rewrite Ht. exact Hr.
Qed.

(** Any event does what the model says, and one that waits forever is not to
    be reached. *)
Lemma spec_perform {D A} `{D -< E} `{Modelled W D} `{!Performs W D E} (e : D A) w (Q : W -> A -> Prop) :
  match perform e w with Some (w', a) => Q w' a | None => False end -> spec (embed e) w Q.
Proof.
  intros HQ. destruct (perform e w) as [[w' a] |] eqn:He; [| destruct HQ ]. exists w', a. split; [| exact HQ ].
  unfold run, embed, Embeddable_itree. rewrite interp_state_trigger. unfold handle_event.
  rewrite performs, He. reflexivity.
Qed.

(** A loop, with an invariant [I n] on its state and the world: [n] bounds the
    steps to come, and each step that goes on makes it smaller. *)
Lemma spec_iter_within {S A} (step : S -> itree E (S + A)) (I : nat -> S -> W -> Prop) Q :
  (forall n s w, I n s w ->
     spec (step s) w (fun w' r =>
       match r with inl s' => exists m, m < n /\ I m s' w' | inr a => Q w' a end)) ->
  forall n s w, I n s w -> spec (ITree.iter step s) w Q.
Proof.
  intros Hstep n. induction n as [n IH] using lt_wf_ind. intros s w HI.
  eapply spec_eutt; [ rewrite unfold_iter; reflexivity |].
  apply spec_bind. eapply spec_weaken; [| apply Hstep, HI ]. intros w' [s' | a] Hr; cbn beta iota.
  - destruct Hr as (m & Hm & HI'). eapply spec_eutt; [ apply tau_eutt |]. eapply IH; eauto.
  - apply spec_ret. exact Hr.
Qed.

(** The same where a [measure] of the state is that bound. *)
Lemma spec_iter {S A} (step : S -> itree E (S + A)) (I : S -> W -> Prop) (measure : S -> nat) Q :
  (forall s w, I s w ->
     spec (step s) w (fun w' r =>
       match r with inl s' => I s' w' /\ measure s' < measure s | inr a => Q w' a end)) ->
  forall s w, I s w -> spec (ITree.iter step s) w Q.
Proof.
  intros Hstep s w HI. apply (spec_iter_within step (fun n s w => n = measure s /\ I s w) Q) with (n := measure s); [| auto ].
  intros n s1 w1 [-> H1]. eapply spec_weaken; [| apply Hstep, H1 ]. intros w' [s' | a]; [| auto ].
  intros [H2 Hlt]. eauto.
Qed.

(** A program that runs to its end satisfies what the end does. *)
Lemma spec_exec {A} (fuel : nat) (t : itree E A) w (Q : W -> A -> Prop) :
  match exec fuel t w with Some (w', a) => Q w' a | None => False end -> spec t w Q.
Proof.
  revert t w. induction fuel as [| fuel IH]; intros t w; [ intros [] |]. cbn [exec].
  intros Hr. eapply spec_eutt; [ rewrite (itree_eta t); reflexivity |]. revert Hr.
  destruct (observe t) as [a | t' | X e k]; intros Hr.
  - apply (spec_ret a). exact Hr.
  - eapply spec_eutt; [ apply tau_eutt |]. apply IH. exact Hr.
  - destruct (perform e w) as [[w1 x] |] eqn:He; [| destruct Hr ]. destruct (IH _ _ Hr) as (w2 & a & Hk & HQ).
    exists w2, a. split; [| exact HQ ].
    unfold run in *. rewrite interp_state_vis. unfold handle_event at 1. rewrite He.
    rewrite bind_ret_l, tau_eutt. exact Hk.
Qed.

End Spec.

(** ** What a specification says *)

(** The result of [o], if it has one within [fuel] steps. *)
Fixpoint result {R} (fuel : nat) (o : itree' void1 R) : option R :=
  match fuel, o with
  | S fuel, TauF t => result fuel (observe t)
  | S _, RetF a => Some a
  | _, _ => None
  end.

Lemma result_eutt {R} (t : itree void1 R) a : t ≈ ITreeDefinition.Ret a -> exists fuel, result fuel (observe t) = Some a.
Proof.
  intros Heq. punfold Heq. red in Heq. change (observe (ITreeDefinition.Ret a)) with (@RetF void1 R (itree void1 R) a) in Heq.
  enough (Hall : forall o o', eqitF eq true true id (upaco2 (eqit_ eq true true id) bot2) o o' ->
      match o' with RetF a => exists fuel, result fuel o = Some a | _ => True end) by exact (Hall _ _ Heq).
  clear. intros o o' Ho. induction Ho; auto.
  - subst. now exists 1.
  - destruct ot2 as [a | |]; auto. destruct IHHo as [fuel Hfuel]. now exists (S fuel).
Qed.

(** What [run] repeats, from a world and the program left. *)
Definition run_step {W E} `{Modelled W E} {A} (p : W * itree E A) : itree void1 ((W * itree E A) + (W * A)) :=
  ITree.bind
    (match observe (snd p) with
     | RetF a => fun w => ITreeDefinition.Ret (w, inr a)
     | TauF t => fun w => ITreeDefinition.Ret (w, inl t)
     | VisF e k => fun w => ITree.map (fun r => (fst r, inl (k (snd r)))) (handle_event _ e w)
     end (fst p))
    (fun r => ITreeDefinition.Ret (match snd r with inl t => inl (fst r, t) | inr a => inr (fst r, a) end)).

Lemma result_run {W E} `{Modelled W E} {A} fuel : forall (t : itree E A) w, result fuel (observe (run t w)) = exec fuel t w.
Proof.
  induction fuel as [| fuel IH]; intros t w; [ reflexivity |]. cbn [exec].
  change (run t w) with (ITree.iter run_step (w, t)).
  pose (k0 := fun r : (W * itree E A) + (W * A) =>
    match r with inl p => Tau (ITree.iter run_step p) | inr r => ITreeDefinition.Ret r end).
  assert (Hgo : forall w t, k0 (inl (w, t)) = Tau (run t w)) by reflexivity.
  assert (Hend : forall r, k0 (inr r) = ITreeDefinition.Ret r) by reflexivity.
  change (observe (ITree.iter run_step (w, t))) with (observe (ITree.bind (run_step (w, t)) k0)).
  clearbody k0. unfold run_step. cbn [fst snd]. destruct (observe t) as [a | t' | X e k].
  - change (result (S fuel) (observe (k0 (inr (w, a)))) = Some (w, a)). now rewrite Hend.
  - change (result (S fuel) (observe (k0 (inl (w, t')))) = exec fuel t' w). rewrite Hgo. apply IH.
  - unfold handle_event. destruct (perform e w) as [[w1 x] |].
    { change (result (S fuel) (observe (k0 (inl (w1, k x)))) = exec fuel (k x) w1). rewrite Hgo. apply IH. }
    clear. induction fuel as [| fuel IH]; [ reflexivity | exact IH ].
Qed.

(** Only what has run to its end satisfies one. *)
Lemma spec_iff_exec {W E} `{Modelled W E} {A} (t : itree E A) w (Q : W -> A -> Prop) :
  spec t w Q <-> exists fuel w' a, exec fuel t w = Some (w', a) /\ Q w' a.
Proof.
  split.
  - intros (w' & a & Hrun & HQ). apply result_eutt in Hrun. destruct Hrun as [fuel Hrun].
    rewrite result_run in Hrun. now exists fuel, w', a.
  - intros (fuel & w' & a & Hrun & HQ). apply (spec_exec fuel). now rewrite Hrun.
Qed.

(** ** A part of the world *)

Section Parts.
Context {V W : Type} (part : W -> V) `{!Part part}.

(** What the model [M] of the events of [E] says of a [V], the model [N] does
    to that part of a [W], and nothing to the rest.  [M] promises nothing of
    the events of [E] that are on the rest. *)
Class Within (E : Type -> Type) (M : Modelled V E) (N : Modelled W E) : Prop :=
  within : forall T (e : E T) w v x, M T e (part w) = Some (v, x) -> N T e w = Some (put v w, x).

#[export] Instance within_part {E} (M : Modelled V E) : Within E M (at_part part M) | 0.
Proof. intros T e w v x He. unfold at_part. now rewrite He. Qed.
#[export] Instance within_sum {E F} (M : Modelled V E) (M' : Modelled V F) N N'
  `{!Within E M N} `{!Within F M' N'} : Within (E +' F) (sum_model (H := M) (H0 := M')) (sum_model (H := N) (H0 := N')) | 1.
Proof. intros T [e | e] w v x He; [ exact (Within0 T e w v x He) | exact (Within1 T e w v x He) ]. Qed.
#[export] Instance within_nothing {E} (N : Modelled W E) : Within E nothing N | 10.
Proof. intros T e w v x He. discriminate. Qed.

(** What is proved of a program in a [V] holds in every world with a [V] in
    it, of which the program leaves the rest alone.  So the rules and theorems
    of each effect are those of a program with others too:
    [apply (spec_at part)] goes from the whole world to its [part].

    [M] is found by [Within], from [N]; its type is written out for it not to be
    looked for by itself. *)
Theorem spec_at {E} {M : forall T, E T -> V -> option (V * T)} {N : Modelled W E} `{!Within E M N} {A} (t : itree E A) w (Q : W -> A -> Prop) :
  spec (H := M) t (part w) (fun v a => Q (put v w) a) -> spec (H := N) t w Q.
Proof.
  intros (fuel & v & a & Hrun & HQ)%spec_iff_exec. apply (spec_exec fuel).
  enough (exec fuel t w = Some (put v w, a)) as -> by exact HQ. clear HQ.
  revert t w Hrun. induction fuel as [| fuel IH]; intros t w; cbn [exec]; [ discriminate |].
  destruct (observe t) as [b | t' | X e k].
  - intros [= <- <-]. now rewrite put_part.
  - apply IH.
  - unfold perform. destruct (M X e (part w)) as [[v1 x] |] eqn:He; [| discriminate ].
    rewrite (within _ _ _ _ _ He). intros Hrun. rewrite <- (put_put v v1). apply IH. now rewrite part_put.
Qed.
End Parts.
#[export] Hint Mode Within - - - - + - + : typeclass_instances.
