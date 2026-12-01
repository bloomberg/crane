(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** How [ST.interp] runs a program: [Ret], [Tau], [bind] and one event at
    a time, and what [ST.run] returns.  [hstep] is [ST.handle] as a
    function on stores, without the tree. *)

From Stdlib Require Import
  Arith.PeanoNat
  Morphisms
  Setoid
.

From Paco Require Import paco.

From ITree Require Import
  Events.Exception
  Events.State
  Events.StateFacts
  ITree
  ITreeFacts
.

From Crane Require Import
  Monads.Error
  Monads.ITree
  Monads.ST
  Utils.HMap
.

Import Monads.
Local Open Scope monad_scope.

Section Interp.

  Context {V : nat -> Type} {E : Type -> Type} `{exceptE Err -< E}.
  (** The effects of a program in the model. *)
  Notation E' := (ST.Event ST.model_refs V +' E).

  (** [Ret] leaves the store alone, up to strong bisimulation. *)
  Lemma interp_ret {R} (r : R) (m : mem V) :
    ST.interp _ (ITreeDefinition.Ret r : itree E' R) m ≅ Ret (m, r).
  Proof. apply interp_state_ret. Qed.

  (** [interp_ret] up to [eutt], the equivalence [spec] uses. *)
  Lemma interp_ret_eutt {R} (r : R) (m : mem V) :
    ST.interp _ (ITreeDefinition.Ret r : itree E' R) m ≈ Ret (m, r).
  Proof. rewrite interp_ret. reflexivity. Qed.

  (** A bind threads the store from the head into the continuation. *)
  Lemma interp_bind {A B} (t : itree E' A) (k : A -> itree E' B) (m : mem V) :
    ST.interp _ (ITree.bind t k) m
    ≅ ITree.bind (ST.interp _ t m) (fun p => ST.interp _ (k (snd p)) (fst p)).
  Proof. apply interp_state_bind. Qed.

  (** A single event is run by the handler. *)
  Lemma interp_trigger {R} (e : E' R) (m : mem V) :
    ST.interp _ (ITree.trigger e) m ≈ ST.handle_leave_rest _ e m.
  Proof. apply interp_state_trigger. Qed.

  (** Run the head of a bind whose effect on the store is already known, and
      continue with the rest of the program in the resulting store. *)
  Lemma interp_bind_ret_l {A B} (t : itree E' A) (k : A -> itree E' B)
    (m m' : mem V) (r : A) (rest : itree E (mem V * B)) :
    ST.interp _ t m ≈ Ret (m', r) ->
    ST.interp _ (k r) m' ≈ rest ->
    ST.interp _ (ITree.bind t k) m ≈ rest.
  Proof.
    intros Ht Hk. rewrite interp_bind, Ht. setoid_rewrite bind_ret_l. exact Hk.
  Qed.

End Interp.

(** [ST.handle] as a function: the new store and the answer, or [None]
    exactly where [ST.handle] fails. *)
Section HStep.

  Context {V : nat -> Type}.

  (** One event against the store, as [ST.handle] performs it. *)
  Definition hstep {A : Type} (e : ST.Event ST.model_refs V A) (m : mem V)
    : option (mem V * A) :=
    match e in ST.Event _ _ X return option (mem V * X) with
    | NewRef _ _ c v => let l := ST.fresh m in Some (add (l, c) v m, l)
    | ReadRef _ _ c l =>
      match lookup (l, c) m with
      | Some v => Some (m, v)
      | None => None
      end
    | WriteRef _ _ c l v => Some (add (l, c) v m, tt)
    | NewArray _ _ c n def =>
      let b := ST.fresh m in Some (ST.fill c def b n m, ST.MkArrayLoc b n)
    | ReadArray _ _ c a i =>
      let '(ST.MkArrayLoc b n) := a in
      if Nat.ltb i n then
        match lookup (b + i, c) m with
        | Some v => Some (m, v)
        | None => None
        end
      else None
    | WriteArray _ _ c a i v =>
      let '(ST.MkArrayLoc b n) := a in
      if Nat.ltb i n then Some (add (b + i, c) v m, tt) else None
    | ArrayLength _ _ c a => let '(ST.MkArrayLoc _ n) := a in Some (m, n)
    | EmptyArray _ _ c => Some (m, ST.MkArrayLoc (ST.fresh m) 0)
    end.

  Context {E : Type -> Type} `{exceptE Err -< E}.

  (** Where [hstep] answers, [ST.handle] returns that answer at once. *)
  Lemma handle_hstep_some {A} (e : ST.Event ST.model_refs V A) (m : mem V) (p : mem V * A) :
    hstep e m = Some p -> ST.handle (E := E) A e m = Ret p.
  Proof.
    destruct e; cbn;
      repeat match goal with
             | |- context [match ?x with _ => _ end] => destruct x
             end;
      intros Hs; try discriminate; injection Hs as <-; reflexivity.
  Qed.

  (** Where [hstep] has no answer, [ST.handle] fails. *)
  Lemma handle_hstep_none {A} (e : ST.Event ST.model_refs V A) (m : mem V) :
    hstep e m = None -> exists s, ST.handle (E := E) A e m = failwith s.
  Proof.
    destruct e; cbn;
      repeat match goal with
             | |- context [match ?x with _ => _ end] => destruct x
             end;
      intros Hs; try discriminate; eexists; reflexivity.
  Qed.

End HStep.

(** [ST.interp] one step at a time: its unfolding on [Ret], [Tau] and the
    two kinds of visible event, up to strong bisimulation. *)
Section Unfold.

  Context {V : nat -> Type} {E : Type -> Type} `{exceptE Err -< E}.
  (** The effects of a program in the model. *)
  Notation E' := (ST.Event ST.model_refs V +' E).

  (** One step of [ST.interp]. *)
  Lemma interp_unfold {R} (t : itree E' R) (m : mem V) :
    ST.interp R t m
    ≅ match observe t with
      | RetF r => Ret (m, r)
      | TauF t' => Tau (ST.interp R t' m)
      | VisF e k =>
          ITree.bind (ST.handle_leave_rest _ e m)
            (fun x => Tau (ST.interp R (k (snd x)) (fst x)))
      end.
  Proof.
    unfold ST.interp. rewrite unfold_interp_state.
    destruct (observe t); cbn; reflexivity.
  Qed.

  (** A silent step stays a silent step. *)
  Lemma interp_tau {R} (t : itree E' R) (m : mem V) :
    ST.interp R (Tau t) m ≅ Tau (ST.interp R t m).
  Proof. rewrite interp_unfold. reflexivity. Qed.

  (** A store event [hstep] answers becomes a silent step into the
      continuation, on the new store. *)
  Lemma interp_vis_inl {X R} (e : ST.Event ST.model_refs V X)
    (k : X -> itree E' R) (m m' : mem V) (x : X) :
    hstep e m = Some (m', x) ->
    ST.interp R (Vis (inl1 e) k) m ≅ Tau (ST.interp R (k x) m').
  Proof.
    intros Hs. rewrite interp_unfold. cbn [observe _observe ST.handle_leave_rest].
    rewrite (handle_hstep_some e m (m', x) Hs). unfold Ret. rewrite bind_ret_l. reflexivity.
  Qed.

  (** Any other event is passed through, the store unchanged. *)
  Lemma interp_vis_inr {X R} (f : E X) (k : X -> itree E' R) (m : mem V) :
    ST.interp R (Vis (inr1 f) k) m ≅ Vis f (fun x => Tau (ST.interp R (k x) m)).
  Proof.
    rewrite interp_unfold. cbn. rewrite bind_bind, bind_trigger.
    apply eqit_Vis. intros x. apply (bind_ret_l (m, x)).
  Qed.

End Unfold.

Section Run.

  Context {V : nat -> Type} {E : Type -> Type} `{exceptE Err -< E}.

  (** [ST.run] returns what the program returns, interpreted in the model
      from the empty store. *)
  Lemma run_ret {A} (f : forall R : ST.Refs, itree (ST.Event R V +' E) A) (m : mem V) (r : A) :
    ST.interp _ (f ST.model_refs) (@HMap.empty _ _ _ (ST.hmap V)) ≈ Ret (m, r) ->
    ST.run f ≈ Ret r.
  Proof.
    intros Hf. unfold ST.run.
    rewrite Hf. setoid_rewrite map_ret. reflexivity.
  Qed.

  (** [ST.run_global] is [ST.run] in the model, so the facts about one are
      facts about the other. *)
  Lemma run_global_run {A} (f : forall R : ST.Refs, itree (ST.Event R V +' E) A) :
    ST.run_global f = ST.run f.
  Proof. reflexivity. Qed.

End Run.
