(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Total-correctness specifications for ST programs.

    [spec t m Q] says that [t], interpreted from store [m] by
    [ST.interp], terminates without raising, in a store and with a result
    satisfying [Q].  It composes through [bind] ([spec_bind]), with one
    rule per operation and a loop rule for [ST.for_each_with]; [run]
    turns a specification of a whole program into an equation on [ST.run].

    A program is specified in the model, [ST.model_refs], where a reference is
    a location and an array its first location and size.  The store holds a
    value of type [A] at a location and [A]'s code: [read_at] and [write_at]
    read and write it there, through [code_ok]. *)

From Stdlib Require Import
  Arith.PeanoNat
  Classes.EquivDec
  Lia
  List
.

From ITree Require Import
  Events.Exception
  ITree
  ITreeFacts
.

From Crane Require Import
  Monads.Error
  Monads.ITree
  Monads.MonadFacts
  Monads.ST
  Monads.STFacts
  Utils.HAList
  Utils.ListLength
  Utils.HMap
.

Import Monads.
Import ListNotations.
Local Open Scope monad_scope.

Section Store.

  Context {V : nat -> Type}.

  (** A lookup finds the value just added at its key.  The key is written
      as a pair, so that its code gives the value's type [V c]. *)
  Lemma lookup_add_eq (l c : nat) (v : V c) (m : mem V) :
    lookup (l, c) (add (l, c) v m) = Some v.
  Proof. exact (hmap_lookup_add_eq (hmap := ST.hmap V) (l, c) v m). Qed.

  (** Adding at one key leaves every other key alone. *)
  Lemma lookup_add_ne (l c l' c' : nat) (v : V c') (m : mem V) :
    (l, c) <> (l', c') -> lookup (l, c) (add (l', c') v m) = lookup (l, c) m.
  Proof. exact (hmap_lookup_add_ne (hmap := ST.hmap V) (l, c) (l', c') v m). Qed.

  (** The value of type [A] at location [l]. *)
  Definition read_at {A : Type} `{Code V A} (l : nat) (m : mem V) : option A :=
    match code_ok V A in _ = X return option X with
    | eq_refl => lookup (l, code V A) m
    end.

  (** Store [a], of type [A], at location [l]. *)
  Definition write_at {A : Type} `{Code V A} (l : nat) (a : A) (m : mem V) : mem V :=
    match code_ok V A in _ = X return X -> mem V with
    | eq_refl => fun a => add (l, code V A) a m
    end a.

  (** Reading a location returns what was last written there. *)
  Lemma read_at_write_at_eq {A} `{Code V A} l a m : read_at l (write_at l a m) = Some a.
  Proof.
    destruct H as [c e]. subst A. cbn [read_at write_at code code_ok].
    apply lookup_add_eq.
  Qed.

  (** Writing one location does not change another. *)
  Lemma read_at_write_at_ne {A} `{Code V A} l l' a m : l <> l' -> read_at l (write_at l' a m) = read_at l m.
  Proof.
    destruct H as [c e]. subst A. cbn [read_at write_at code code_ok]. intros Hne.
    apply lookup_add_ne. intros [=]. contradiction.
  Qed.

  (** The maximum computed by [ST.fresh] never drops below its start. *)
  Lemma fresh_step_ge (l : mem V) :
    forall acc, acc <= fold_halist (nat * nat) (key_type V) (fun k _ acc => Nat.max (fst k) acc) acc l.
  Proof.
    induction l as [|[[n' j'] v'] l IH]; intros acc; cbn; [ lia |].
    etransitivity; [| apply IH ]. lia.
  Qed.

  (** Every occupied location lies below [ST.fresh]. *)
  Lemma fresh_gt (m : mem V) : forall k j w, lookup (k, j) m = Some w -> k < ST.fresh m.
  Proof.
    unfold ST.fresh.
    enough (Hgen : forall acc k j w, lookup (k, j) m = Some w ->
              k <= fold_halist (nat * nat) (key_type V) (fun k _ acc => Nat.max (fst k) acc) acc m)
      by (intros k j w Hlk; apply Nat.lt_succ_r; eapply Hgen; exact Hlk).
    induction m as [|[[n' j'] v'] m IH]; intros acc k j w Hlk; cbn -[equiv_dec] in Hlk |- *;
      [ discriminate |].
    match type of Hlk with context [match ?d with left _ => _ | right _ => _ end] =>
      destruct d as [e | ne]
    end.
    - injection e as -> ->. etransitivity; [| apply fresh_step_ge ]. lia.
    - eapply IH. exact Hlk.
  Qed.

  (** Nothing is stored at or past the fresh location. *)
  Lemma read_at_fresh {A} `{Code V A} m k : ST.fresh m <= k -> read_at k m = None.
  Proof.
    destruct H as [c e]. subst A. cbn [read_at code code_ok]. intros Hk.
    destruct (lookup (k, c) m) as [w |] eqn:Hlk; [| reflexivity ].
    apply fresh_gt in Hlk. lia.
  Qed.

  (** Every cell from [ST.fresh] on is unbound, whatever its code. *)
  Lemma lookup_fresh_none (m : mem V) (l c : nat) :
    ST.fresh m <= l -> lookup (l, c) m = None.
  Proof.
    intros Hl. destruct (lookup (l, c) m) as [w |] eqn:Hlk; [| reflexivity ].
    apply fresh_gt in Hlk. lia.
  Qed.

  (** [ST.fill] leaves every cell it does not fill alone. *)
  Lemma lookup_fill_out c (v : V c) (b n : nat) (m : mem V) (l j : nat) :
    ~ (b <= l < b + n /\ j = c) ->
    lookup (l, j) (ST.fill c v b n m) = lookup (l, j) m.
  Proof.
    revert b m. induction n as [|n IH]; intros b m Hn; cbn [ST.fill]; [reflexivity|].
    rewrite IH by lia. apply lookup_add_ne. intros Hk. injection Hk as -> ->. lia.
  Qed.

  (** Every cell [ST.fill] fills holds the fill value. *)
  Lemma lookup_fill_in c (v : V c) (b n : nat) (m : mem V) (l : nat) :
    b <= l < b + n -> lookup (l, c) (ST.fill c v b n m) = Some v.
  Proof.
    revert b m. induction n as [|n IH]; intros b m Hn; cbn [ST.fill]; [lia|].
    destruct (Nat.eq_dec l b) as [->|Hne].
    - rewrite lookup_fill_out by lia. apply lookup_add_eq.
    - apply IH. lia.
  Qed.

End Store.

(** The first [S i] elements of [vs] are its first [i] and element [i]. *)
Lemma firstn_nth_error_S {A} (vs : list A) i v :
  nth_error vs i = Some v -> firstn (S i) vs = firstn i vs ++ [v].
Proof.
  revert vs. induction i as [|i IH]; intros [|w vs] Hv; cbn in Hv |- *; try discriminate.
  - injection Hv as ->. reflexivity.
  - f_equal. apply IH, Hv.
Qed.

Section Spec.

  Context {E : Type -> Type} `{exceptE Err -< E} {V : nat -> Type}.
  (** The effects of a program in the model. *)
  Abbreviation E' := (ST.stE ST.model_refs V +' E).

  (** [t] run from [m] returns, without raising, a final store and result
      satisfying [Q]. *)
  Definition spec {A} (t : itree E' A) (m : mem V) (Q : mem V -> A -> Prop) : Prop :=
    exists m' v, ST.interp _ t m ≈ Ret (m', v) /\ Q m' v.


  (** A pure value leaves the store as it is. *)
  Lemma spec_ret {A} (v : A) m (Q : mem V -> A -> Prop) :
    Q m v -> spec (Ret v) m Q.
  Proof. intros HQ. exists m, v. split; [ apply interp_ret_eutt | exact HQ ]. Qed.

  (** Sequencing: the continuation's specification is the postcondition of
      the first step. *)
  Lemma spec_bind {A B} (t : itree E' A) (k : A -> itree E' B) m Q :
    spec t m (fun m' v => spec (k v) m' Q) ->
    spec (ITree.bind t k) m Q.
  Proof.
    intros (m1 & v1 & Ht & m2 & v2 & Hk & HQ).
    exists m2, v2. split; [ eapply interp_bind_ret_l; eassumption | exact HQ ].
  Qed.

  (** Consequence: a postcondition may be weakened. *)
  Lemma spec_weaken {A} (t : itree E' A) m (Q Q' : mem V -> A -> Prop) :
    (forall m' v, Q m' v -> Q' m' v) -> spec t m Q -> spec t m Q'.
  Proof. intros HQ (m' & v & Ht & Hv). exists m', v. auto. Qed.

  
  Lemma spec_eutt_rewrite {A} (t t' : itree E' A) m Q :
    t ≈ t' -> 
    spec t m Q ->
    spec t' m Q.  
    Proof.
      intros Hrewrite spec_t.
      unfold spec in *.
      destruct spec_t as [m_t [v_t [Q_interp Q_m]]].
      exists m_t,v_t.
      split.
      - etransitivity.   
        rewrite <- Hrewrite.
        eapply Q_interp.
        reflexivity.
      - assumption.  
    Qed.

  (** An operation whose handler returns [Ret (m', v)]. *)
  Local Ltac run_op HQ :=
    eexists _, _; split; [| exact HQ ];
    unfold ST.new_ref, ST.write_ref; cbn [code code_ok];
    rewrite interp_trigger; cbn; reflexivity.

  (** A new reference is the fresh location, holding [v]. *)
  Lemma new_ref {A} `{Code V A} (v : A) m (Q : mem V -> nat -> Prop) :
    Q (write_at (ST.fresh m) v m) (ST.fresh m) ->
    spec (ST.new_ref (R := ST.model_refs) v) m Q.
  Proof. destruct H0 as [c e]. subst A. intros HQ. run_op HQ. Qed.

  (** Reading a reference returns its value and leaves the store alone. *)
  Lemma read_ref {A} `{Code V A} (ref : nat) m v (Q : mem V -> A -> Prop) :
    read_at ref m = Some v -> Q m v ->
    spec (ST.read_ref (R := ST.model_refs) ref) m Q.
  Proof.
    destruct H0 as [c e]. subst A. cbn [read_at write_at code code_ok]. intros Hlk HQ. exists m, v. split; [| exact HQ ].
    unfold ST.read_ref. cbn [code code_ok]. rewrite interp_trigger. cbn -[lookup]. rewrite Hlk.
    reflexivity.
  Qed.

  (** Writing a reference updates its location; it never fails. *)
  Lemma write_ref {A} `{Code V A} (ref : nat) (a : A) m (Q : mem V -> unit -> Prop) :
    Q (write_at ref a m) tt ->
    spec (ST.write_ref (R := ST.model_refs) ref a) m Q.
  Proof. destruct H0 as [c e]. subst A. intros HQ. run_op HQ. Qed.

  (** [fill] leaves the cells below [key] alone. *)
  Lemma fill_below c (v : V c) n : forall key m j c', j < key ->
    lookup (j, c') (fill c v key n m) = lookup (j, c') m.
  Proof.
    induction n as [|n IH]; intros key m j c' Hj; [ reflexivity |]. cbn [fill].
    rewrite IH by lia. apply lookup_add_ne. intros [=]; lia.
  Qed.

  (** [fill] puts [v] in each of the [n] cells from [key]. *)
  Lemma fill_at c (v : V c) n : forall key m k, k < n -> lookup (key + k, c) (fill c v key n m) = Some v.
  Proof.
    induction n as [|n IH]; intros key m k Hk; [ lia |]. cbn [fill]. destruct k as [|k].
    - rewrite Nat.add_0_r, fill_below by lia. apply lookup_add_eq.
    - replace (key + S k) with (S key + k) by lia. apply IH. lia.
  Qed.

  (** A new array of [n] elements occupies [n] locations from some base, each
      holding [def]. *)
  Lemma new_array {A} `{Code V A} n (def : A) m (Q : mem V -> ST.ArrayLoc A -> Prop) :
    (forall base m', (forall k, k < n -> read_at (base + k) m' = Some def) -> Q m' (ST.MkArrayLoc base n)) ->
    spec (ST.new_array (R := ST.model_refs) n def) m Q.
  Proof.
    destruct H0 as [c e]. subst A. intros HQ. eexists _, _. split.
    - unfold ST.new_array. cbn [code code_ok]. rewrite interp_trigger. cbn. reflexivity.
    - apply HQ. intros k Hk. cbn [read_at code code_ok]. apply fill_at. exact Hk.
  Qed.

  (** An empty array has no element; it takes no location. *)
  Lemma empty_array {A} `{Code V A} m (Q : mem V -> ST.ArrayLoc A -> Prop) :
    Q m (ST.MkArrayLoc (ST.fresh m) 0) ->
    spec (ST.empty_array (R := ST.model_refs)) m Q.
  Proof.
    destruct H0 as [c e]. subst A. intros HQ. exists m, (ST.MkArrayLoc (ST.fresh m) 0). split; [| exact HQ ].
    unfold ST.empty_array. cbn [code code_ok]. rewrite interp_trigger. cbn. reflexivity.
  Qed.

  (** An array's length is the size it was made with; the store is left
      alone. *)
  Lemma array_length {A} `{Code V A} base n m (Q : mem V -> nat -> Prop) :
    Q m n -> spec (ST.array_length (R := ST.model_refs) (ST.MkArrayLoc (A := A) base n)) m Q.
  Proof.
    destruct H0 as [c e]. subst A. intros HQ. exists m, n. split; [| exact HQ ].
    unfold ST.array_length. cbn [code code_ok]. rewrite interp_trigger. cbn. reflexivity.
  Qed.

  (** Reading an element in range returns the value at [base + i]. *)
  Lemma read_array {A} `{Code V A} base n i m v (Q : mem V -> A -> Prop) :
    i < n -> read_at (base + i) m = Some v -> Q m v ->
    spec (ST.read_array (R := ST.model_refs) (ST.MkArrayLoc base n) i) m Q.
  Proof.
    destruct H0 as [c e]. subst A. cbn [read_at write_at code code_ok]. intros Hi Hlk HQ. exists m, v. split; [| exact HQ ].
    unfold ST.read_array. cbn [code code_ok]. rewrite interp_trigger. cbn -[Nat.ltb lookup].
    rewrite (proj2 (Nat.ltb_lt i n) Hi), Hlk. reflexivity.
  Qed.

  (** Writing an element in range updates location [base + i]. *)
  Lemma write_array {A} `{Code V A} base n i (v : A) m (Q : mem V -> unit -> Prop) :
    i < n -> Q (write_at (base + i) v m) tt ->
    spec (ST.write_array (R := ST.model_refs) (ST.MkArrayLoc base n) i v) m Q.
  Proof.
    destruct H0 as [c e]. subst A. cbn [read_at write_at code code_ok]. intros Hi HQ. eexists _, tt. split; [| exact HQ ].
    unfold ST.write_array. cbn [code code_ok]. rewrite interp_trigger. cbn -[Nat.ltb add].
    rewrite (proj2 (Nat.ltb_lt i n) Hi). reflexivity.
  Qed.

  (** [write_from] writes [xs] from position [i] of an array large
      enough, and no location outside them. *)
  Lemma write_from {A} `{Code V A} base n (xs : list A) : forall i m (Q : mem V -> unit -> Prop),
    i + length xs <= n ->
    (forall m', (forall k, k < length xs -> read_at (base + i + k) m' = nth_error xs k) ->
       (forall l, l < base + i \/ base + i + length xs <= l -> read_at (A := A) l m' = read_at l m) ->
       Q m' tt) ->
    spec (ST.write_from (R := ST.model_refs) (ST.MkArrayLoc base n) i xs) m Q.
  Proof.
    induction xs as [|x xs IH]; intros i m Q Hn HQ; cbn [ST.write_from].
    - apply spec_ret, HQ; [ cbn; lia | reflexivity ].
    - cbn [length] in Hn. apply spec_bind. eapply write_array; [ lia |].
      apply IH; [ lia |]. intros m' Hcells Hframe. apply HQ.
      + intros [|k] Hk; cbn [nth_error].
        * rewrite Nat.add_0_r, Hframe by lia. apply read_at_write_at_eq.
        * replace (base + i + S k) with (base + S i + k) by lia. apply Hcells. cbn [length] in Hk. lia.
      + intros l Hl. cbn [length] in Hl. rewrite Hframe by lia. apply read_at_write_at_ne. lia.
  Qed.

  (** An array from a list occupies [length xs] locations from some base,
      holding [xs] in order. *)
  Lemma array_of_list {A} `{Code V A} (xs : list A) m (Q : mem V -> ST.ArrayLoc A -> Prop) :
    (forall base m', (forall k, k < length xs -> read_at (base + k) m' = nth_error xs k) ->
       Q m' (ST.MkArrayLoc base (length xs))) ->
    spec (ST.array_of_list (R := ST.model_refs) xs) m Q.
  Proof.
    intros HQ. destruct xs as [|x xs]; cbn [ST.array_of_list].
    - apply empty_array, HQ. cbn. lia.
    - apply spec_bind, new_array. rewrite length_onto_spec. intros base m1 Hfill.
      apply spec_bind. eapply write_from; [ lia |]. intros m' Hcells Hframe.
      apply spec_ret, HQ. intros [|k] Hk; cbn [nth_error].
      + rewrite Nat.add_0_r, Hframe by lia. rewrite <- (Nat.add_0_r base). apply Hfill. lia.
      + replace (base + S k) with (base + 1 + k) by lia. apply Hcells. cbn [length] in Hk. lia.
  Qed.

  (** [read_below arr i acc] reads the first [i] elements of an array
      whose cells hold [vs] in front of [acc]. *)
  Lemma read_below {A} `{Code V A} base n (vs : list A) m :
    length vs = n -> (forall k, k < n -> read_at (base + k) m = nth_error vs k) ->
    forall i acc (Q : mem V -> list A -> Prop), i <= n -> Q m (firstn i vs ++ acc) ->
    spec (ST.read_below (R := ST.model_refs) (ST.MkArrayLoc base n) i acc) m Q.
  Proof.
    intros Hlen Hcells. induction i as [|i IH]; intros acc Q Hi HQ; cbn [ST.read_below].
    - apply spec_ret. exact HQ.
    - destruct (nth_error vs i) as [v |] eqn:Hv; [| apply nth_error_None in Hv; lia ].
      apply spec_bind. eapply read_array; [ lia | rewrite Hcells by lia; exact Hv |].
      apply IH; [ lia |]. rewrite (firstn_nth_error_S vs i v Hv), <- app_assoc in HQ. exact HQ.
  Qed.

  (** An array whose cells hold [vs] reads back as [vs]. *)
  Lemma array_to_list {A} `{Code V A} base n (vs : list A) m (Q : mem V -> list A -> Prop) :
    length vs = n -> (forall k, k < n -> read_at (base + k) m = nth_error vs k) -> Q m vs ->
    spec (ST.array_to_list (R := ST.model_refs) (ST.MkArrayLoc base n)) m Q.
  Proof.
    intros Hlen Hcells HQ. unfold ST.array_to_list.
    apply spec_bind, array_length. eapply read_below; [ exact Hlen | exact Hcells | lia |].
    rewrite app_nil_r, <- Hlen, firstn_all. exact HQ.
  Qed.

  (** Loop rule, with an invariant [I] on the elements still to visit, the
      accumulator and the store. *)
  Lemma for_each_with {X B} (I : list X -> B -> mem V -> Prop)
    (f : B -> X -> itree E' B) :
    (forall x xs v m, I (x :: xs) v m -> spec (f v x) m (fun m' v' => I xs v' m')) ->
    forall xs v m, I xs v m -> spec (ST.for_each_with xs v f) m (fun m' v' => I [] v' m').
  Proof.
    intros Hf. induction xs as [|x xs IH]; intros v m HI; cbn [ST.for_each_with].
    - apply spec_ret. exact HI.
    - apply spec_bind. eapply spec_weaken; [| apply Hf, HI ]. intros m' v' HI'.
      apply IH, HI'.
  Qed.

End Spec.

Section Run.

  Context {E : Type -> Type} `{exceptE Err -< E} {V : nat -> Type}.

  (** A program specified in the model from the empty store computes,
      under [ST.run], a result its specification describes. *)
  Lemma run {A} (f : forall R : ST.Refs, itree (ST.stE R V +' E) A) (Q : A -> Prop) :
    spec (f ST.model_refs) (@HMap.empty _ _ _ (ST.hmap V)) (fun _ v => Q v) ->
    exists v, ST.run f ≈ Ret v /\ Q v.
  Proof.
    intros (m' & v & Hrun & HQ). exists v. split; [ eapply run_ret, Hrun | exact HQ ].
  Qed.

End Run.
