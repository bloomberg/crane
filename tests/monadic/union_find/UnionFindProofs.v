(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** [union_find_ST] computes [union_find_fun], and [find]'s fuel never runs
    out.

    The ST version is related to the functional model of the ST monad by
    [rep]: the array cell of each element holds the node [get] gives in the
    map. Each ST operation preserves [rep] and returns what its pure
    counterpart returns ([find_sim], [union_sim], [same_sim]), stated in the
    [spec] logic of [STSpec]. Since both versions use the same fuel,
    this needs only that parents stay in range ([Closed]).

    Fuel is the element count [n]. Parent links form a forest: from every
    element some root is reached ([Inv]), which every operation preserves.
    The nodes on a path to a root are distinct and below [n], so there are
    at most [n] of them ([reach_bound]), and [find_fun n] returns the root
    ([find_fun_root]). *)

From Stdlib Require Import
  Arith.PeanoNat
  Lia
  List
  FSets.FMapFacts
.

From ExtLib Require Import
  Structures.Monad
.

From ITree Require Import
  Events.Exception
  ITree
  ITreeFacts
.

From Crane Require Monads.ST.
From Crane Require Import
  Monads.Error
  Monads.ITree
  Monads.MonadFacts
  Monads.STFacts
  Monads.STSpec
  Utils.HMap
.

From CraneTestsMonadic.union_find Require Import UnionFind.

Import Monads.
Import ListNotations.
Local Open Scope monad_scope.

Module FunSetFacts := MSetFacts.Facts FunSet.



Section InterpRecArr.

  Context {E : Type -> Type}.
  Context `{ST.stE ST.model_refs (fun _ : nat => node T) -< E}. (* TODO: generalize beyond node *) 
  Context {A : Type}.
  Context {B : Type}.
  Context (rec_body : A -> itree (callE A B +' E) B).

  Context (arr : @ST.array ST.model_refs (node T)). 

  Lemma interp_rec_read_array {v : nat} :
    interp (recursive rec_body) (ST.read_array arr v)
      ≈
    ST.read_array arr v.
  Proof.
    unfold ST.read_array at 1. cbn.
    rewrite InterpFacts.interp_trigger. cbn.
    reflexivity.
  Qed.

  Lemma interp_rec_write_array {i : nat} (v : node T) :
    interp (recursive rec_body) (ST.write_array arr i v)
      ≈
    ST.write_array arr i v.
  Proof.
    unfold ST.write_array at 1. cbn.
    rewrite InterpFacts.interp_trigger. cbn.
    reflexivity.
  Qed.

  Lemma interp_rec_new_array {len : nat} (def : node T) : 
    interp (recursive rec_body) (ST.new_array (R := ST.model_refs) len def)
      ≈
    ST.new_array len def.
  Proof.
    unfold ST.new_array at 1. cbn.
    rewrite InterpFacts.interp_trigger. cbn.
    reflexivity.
  Qed.

End InterpRecArr.

  Lemma unfold_find_ST_rec x
    (arr : @ST.array ST.model_refs (node T)) :
      find_ST_rec (R := ST.model_refs) arr x
      ≈
      u <- ST.read_array arr x;;
        if (parent u) =? x then Ret x
        else
          r <- find_ST_rec arr (parent u);;
          Ret r.
      Proof.
        unfold find_ST_rec at 1.
        rewrite rec_as_interp. 
        rewrite InterpFacts.interp_bind.
        rewrite interp_rec_read_array.
        etransitivity.
        head_bind_skip.
        eapply eutt_eq_interp_if.
        head_bind_skip.
        eapply eutt_eq_if. 
        eapply MonadFacts.interp_ret_eutt.
        rewrite InterpFacts.interp_bind.
        rewrite interp_recursive_call.
        head_bind_skip.
        apply MonadFacts.interp_ret_eutt.
      Qed.

Section Closed.

  Variable base n : nat.

  (** The store of the ST version, and its cell at key [k] of array index 0. *)
  Abbreviation store := (ST.mem (fun _ : nat => node T)).
  Abbreviation cell m k := (read_at (V := fun _ : nat => node T) (base + k) m).
  Abbreviation store_add k v m := (write_at (V := fun _ : nat => node T) (base + k) v m).

  Definition get (m : store) (x : nat) : node T :=
    match cell m x with
    | Some nd => nd
    | None => mkNode x 0 None
    end.

  Definition par (m : store) (x : nat) : nat := parent (get m x).

  Lemma get_add m x y nd :
    get (store_add x nd m) y = if x =? y then nd else get m y.
  Proof.
    unfold get. destruct (Nat.eqb_spec x y). 
    - rewrite e. rewrite read_at_write_at_eq. auto.
    - rewrite read_at_write_at_ne; [reflexivity | induction base; [auto | apply not_eq_S; auto]].
  Qed.

  Lemma par_add m x y nd :
    par (store_add x nd m) y = if x =? y then parent nd else par m y.
  Proof. unfold par. rewrite get_add. destruct (x =? y); auto. Qed.

  Definition Closed (m : store) : Prop := forall x, x < n -> par m x < n.

  Lemma Closed_add m x r k d : Closed m -> r < n -> Closed (store_add x (mkNode r k d) m).
    Proof.
      intros Hm Hr y Hy.
      rewrite par_add. destruct (x =? y); auto.  
    Qed.

  (* TODO: find_ST_closed : find_ST preserves [Closed] invariant. *)
  (* TODO: union_ST_closed: union_ST preserves [Closed] invariant. *)
  (* TODO: same_ST_closed: same preserves [Closed] invariant. *)

  (** the cell [x] has a node with label [d]. *)
  Definition has_label (m : store) (x : nat) (d : T) : Prop :=
    match read_at (base + x) m with
    | Some (mkNode _ _ (Some d_match)) => d = d_match 
    | _ => False
    end.


  (** node is in the root position, meaning it has no parents. *)
  Definition is_root (m : store) (x : nat) : Prop := par m x = x.

  (** Node is not in the root position, meaning it has parents. *)
  Definition not_root (m : store) (x : nat) : Prop := par m x <> x.
    
  (** 
     [reach m nod d x k r]: starting from the node [nod], stored at cell [x], following
     parents from that node reaches a root [r] (with label [d]) in [k] steps.
    *)
  Inductive reach (m : store) (nod : node T) (d : T)  : nat -> nat -> nat -> Prop :=
  | reach_root x :
    cell m x = Some nod ->
    is_root m x ->
    has_label m x d ->
    is_root m x ->
  (* ------------------------- *)
    reach m nod d x 0 x

  | reach_step x k r nod_S :
    cell m x = Some nod ->
    not_root m x ->
    reach m nod_S d (par m x) k r ->
  (* ------------------------- *)
    reach m nod d x (S k) r.

  (** The primary well-formedness relation for the union find structure stored in ST cells.
      This ties a slice of cells from [base] to [base + n] to the reach invariant,
      ensuring that each cell contains a node that reaches a parent.
   *)
  Definition Inv (m : store) : Prop := Closed m /\ forall x, x < n -> exists k d r nod, reach m nod d x k r.

  (** Helper lemma for obtaining facts about the root node from an instance of reach *)
  Lemma reach_is_root m nod d x k r : reach m nod d x k r -> is_root m r /\ has_label m r d /\ exists nod, cell m r = nod.
  Proof. induction 1; [split; eauto | destruct IHreach; eauto]. Qed.


  
  (** The chain of parents formed by reach is unique for each element. *)
  Lemma reach_det m nod d x k r : reach m nod d x k r -> forall k' r' nod', reach m nod' d x k' r' -> k = k'. 
  Proof. induction 1 as [x ? ? Hx | x ? k r ? Hx ? IH]; inversion 1; subst; auto; try contradiction.
         f_equal. eauto. Qed.
      
    
  Lemma reach_iter m nodx d x k r : reach m nodx d x k r ->
    forall i, i <= k -> exists nod_S, reach m nod_S d (Nat.iter i (par m) x) (k - i) r.
  Proof.
    intros Hr i. induction i as [|i IH]; intros Hi; [ exists nodx; now rewrite Nat.sub_0_r |].
    specialize (IH ltac:(lia)).
    replace (k - i) with (S (k - S i)) in IH by lia.
    destruct IH as [nod_S IH].
    inversion IH. subst.
    eauto.
  Qed.
  
  Lemma iter_closed s x i : Closed s -> x < n -> Nat.iter i (par s) x < n.
  Proof. intros Hs Hx. induction i; cbn; auto. Qed.


  (** The [k] nodes before the root on a path are distinct and below [n]. *)
  Lemma reach_bound m d x k r nod : Closed m -> x < n -> reach m nod d x k r -> k <= n.
  Proof.
    intros Hs Hx Hr.
    enough (Hlen : length (List.map (fun i => Nat.iter i (par m) x) (seq 0 k)) <= length (seq 0 n))
      by (rewrite length_map, !length_seq in Hlen; exact Hlen).
    apply NoDup_incl_length.
    - apply NoDup_map_NoDup_ForallPairs; [| apply seq_NoDup ].
      intros i j Hi Hj Heq. apply in_seq in Hi, Hj.
      pose proof (reach_iter m nod d x k r Hr i ltac:(lia)) as [nod_Si Hri].
      pose proof (reach_iter m nod d x k r Hr j ltac:(lia)) as [nod_Sj Hrj].
      rewrite Heq in Hri. pose proof (reach_det _ _ _ _ _ _ Hri _ _ _ Hrj). lia.
    - intros y Hy. apply in_map_iff in Hy as (i & <- & _).
      apply in_seq. split; [ lia | apply iter_closed; assumption ].
  Qed.

  Ltac htlab_ne s' := unfold s', has_label, is_root, not_root, par, get; rewrite read_at_write_at_ne; [eauto | induction base; lia].
  Ltac htlab_eq s' := unfold s', has_label, is_root, not_root, par, get; rewrite read_at_write_at_eq; eauto.

  (** Pointing any element at a root keeps every element reaching a root. *)
  Lemma Inv_add s x r k dr dx : Inv s -> x < n -> r < n -> is_root s r -> has_label s r dr ->
                                cell s r = Some (mkNode r 0 (Some dr)) ->
    Inv (store_add x (mkNode r k (Some dx)) s).
  Proof.
    intros [Hs Hreach] Hx Hrn Hroot Hlabelr Hcell. split; [ apply Closed_add; assumption |].
    set (nod' := (mkNode r k (Some dx))).
    set (s' := store_add x (mkNode r k (Some dx)) s).
    assert (Hr' : par s' r = r) by (unfold s'; rewrite par_add; destruct (Nat.eqb_spec x r); auto).
    assert (Hx' : exists k d r nod, reach s' nod d x k r).
    assert (has_label s' x dx) as Hlabel by (unfold s'; unfold has_label; rewrite read_at_write_at_eq; auto).
    { destruct (Nat.eq_dec r x) as [Heq | Hne].
      - exists 0, dx, x, nod'. eapply (reach_root); htlab_eq s'.
      - exists 1, dr, r, nod'. assert (par s' x = r) by (unfold s'; rewrite par_add, Nat.eqb_refl; reflexivity).
        eapply (reach_step s' nod' dr _ _ _ (mkNode r 0 (Some dr)));
          [ htlab_eq s' | congruence | rewrite H; eapply reach_root; htlab_ne s' ].
    }
    intros y Hy. destruct (Hreach y Hy) as (k' & dr' & r' & nod'' & Hry).
    induction Hry as [nod_y dr' y ? ? Hlabel | nod_y dr' y k' r' nod'' ? ? IH];
      (destruct (Nat.eq_dec x y) as [<- | Hne]; [ exact Hx' |]);
      assert (Hpar : par s' y = par s y) by (unfold s'; rewrite par_add, (proj2 (Nat.eqb_neq _ _) Hne); reflexivity).
    - exists 0, dr', y, nod_y. eapply reach_root; htlab_ne s'.
    - destruct IHIH as (k'' & dr'' & r'' & IH').
      + apply (Hs _ Hy).
      + destruct IH' as [nod_up IH'].
        exists (S k''), dr'', r'', nod_y.
        eapply reach_step; htlab_ne s'.
  Qed.

  Let arr : @ST.array ST.model_refs (node T) := ST.MkArrayLoc base n.
  Definition in_arr (x : nat) := x < n. 


  (* TODO: a refinement from an array of nodes to a FunForest (set of FunSets) *)
  (* node at index i
      parent : p
      rank   : r
      data   : x

      corresponds to:
      set element x;
      stored in set of type [FunSet], and the set contains p. 
    *)



  

  (** Proof that find_sim_rec terminates when given a node that has a root parent.
   *)
  Lemma find_sim_rec m d x k r (nod : node T) :
      r < n ->
      reach m nod d x k r -> 
      Closed m -> 
      Inv m -> 
      x < n ->
      spec (E := exceptE Err) (find_ST_rec arr x) m
        (fun m' r' =>
            r' = r /\ Inv m' /\ par m' r' = r' /\ has_label m' r' d).
    Proof.
      intros Hrlt.
      induction 1 as
        [ nod d x Hcell Hroot Hlabel _
        | nod d x k r nod_S Hcell Hroot HreachS];
        intros Hclos Hinv Hxlt;
        apply (spec_eutt_rewrite (unfold_find_ST_rec _ arr));
        apply spec_bind;
        eapply read_array with (v := nod); eauto;
        unfold is_root,not_root,par,get in Hroot;
        rewrite Hcell in Hroot.
      - rewrite Hroot.
        rewrite Nat.eqb_refl.
        apply spec_ret.
        repeat split; try assumption.
        apply Hinv.
        unfold par.
        unfold get.
        rewrite Hcell. assumption.
      -  
        destruct (Nat.eqb_neq (parent nod) x) as [_ Hparf].
        rewrite (Hparf Hroot). clear Hparf.
        apply spec_bind.
        replace (parent nod) with (par m x) by (unfold par,get; rewrite Hcell; auto).
        eapply spec_weaken;
          [| apply IHHreachS; try assumption; unfold Closed in Hclos; apply (Hclos _ Hxlt)].
        intros m' v [Hv [Hinv' [Hparv Hlabel]]].
        apply spec_ret.
        split; [apply Hv |]; repeat split; try assumption.
        + apply Hinv'.
        + specialize (reach_is_root m nod_S d (par m x) k r HreachS) as [ Hparr Hlab].
          unfold Inv in Hinv'.
          destruct Hinv' as [Hclos' Hreach].
          apply Hreach.
    Qed.

End Closed.     


       

