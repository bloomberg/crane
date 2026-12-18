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

  (* TODO before merge move to larger utils portion. *)
  Ltac bind_split split_tactic pre_tactic :=
    split_tactic ;[ pre_tactic | intros ]
    ;cbv beta match.

  Ltac head_bind_skip :=
    bind_split ltac:(eapply (eutt_eq_bind' _ ltac:(refine_arg))) ltac:(reflexivity).

  Lemma eutt_eq_interp_if {U} {E0 E1 : Type -> Type}
    (test : bool)
    (t1 t2 : itree E0 U)
    (h : forall T : Type@{interp.u0}, E0 T -> itree E1 T)
    :
    interp h (if test
    then t1
    else t2)
    ≈
    (if test then interp h t1 else interp h t2).
  Proof. destruct test; reflexivity. Qed.

  Lemma interp_ret_eutt {E F R} {f : E ~> itree F} (x: R):
    interp f (Ret x) ≈ Ret x.
  Proof. rewrite unfold_interp. reflexivity. Qed.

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
        apply interp_ret_eutt.
        rewrite InterpFacts.interp_bind.
        rewrite interp_recursive_call.
        head_bind_skip.
        apply interp_ret_eutt.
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

  (* TODO: find_ST_closed *)
  (* TODO: union_ST_closed *)
  (* TODO: same_fun_closed *)

  (** [reach s x k r]: following parents from [x] reaches the root [r] in [k]
      steps. *)

  Definition has_label (m : store) (x : nat) (d : T) : Prop :=
    match read_at (base + x) m with
    | Some (mkNode _ _ (Some d_match)) => d = d_match 
    | _ => False
    end.


  (* node is in the root position, and has no parents. *)
  Definition is_root (m : store) (x : nat) : Prop := par m x = x.

  (* Node is not in the root position, and has parents. *)
  Definition not_root (m : store) (x : nat) : Prop := par m x <> x.
    
  Inductive reach (m : store) (d : T) : nat -> nat -> nat -> Prop :=
  | reach_root x : has_label m x d -> is_root m x -> reach m d x 0 x
  | reach_step x k r : not_root m x -> reach m d (par m x) k r -> reach m d x (S k) r.

  Lemma reach_has_label (m : store) (d : T) (x : nat) (k r : nat)  :
    reach m d x k r -> has_label m r d. 
  Proof. induction 1; assumption. Qed.

  Definition Inv (m : store) : Prop := Closed m /\ forall x, x < n -> exists k d r, reach m d x k r.

    

  Lemma reach_is_root m d x k r : reach m d x k r -> is_root m r /\ has_label m r d.
  Proof. induction 1; [split; auto | destruct IHreach; auto]. Qed.

  Lemma reach_det m d x k r : reach m d x k r -> forall k' r', reach m d x k' r' -> k = k'. 
  Proof. induction 1 as [x ? Hx | x k r ? Hx ? IH]; inversion 1; subst; auto; try contradiction.
         f_equal. eauto. Qed.
      
    
  Lemma reach_iter m d x k r : reach m d x k r ->
    forall i, i <= k -> reach m d (Nat.iter i (par m) x) (k - i) r.
  Proof.
    intros Hr i. induction i as [|i IH]; intros Hi; [ now rewrite Nat.sub_0_r |].
    specialize (IH ltac:(lia)).
    replace (k - i) with (S (k - S i)) in IH by lia.
    inversion IH. subst.
    eauto.
  Qed.
  
  Lemma iter_closed s x i : Closed s -> x < n -> Nat.iter i (par s) x < n.
  Proof. intros Hs Hx. induction i; cbn; auto. Qed.


  (** The [k] nodes before the root on a path are distinct and below [n]. *)
  Lemma reach_bound m d x k r : Closed m -> x < n -> reach m d x k r -> k <= n.
  Proof.
    intros Hs Hx Hr.
    enough (Hlen : length (List.map (fun i => Nat.iter i (par m) x) (seq 0 k)) <= length (seq 0 n))
      by (rewrite length_map, !length_seq in Hlen; exact Hlen).
    apply NoDup_incl_length.
    - apply NoDup_map_NoDup_ForallPairs; [| apply seq_NoDup ].
      intros i j Hi Hj Heq. apply in_seq in Hi, Hj.
      pose proof (reach_iter m d x k r Hr i ltac:(lia)) as Hri.
      pose proof (reach_iter m d x k r Hr j ltac:(lia)) as Hrj.
      rewrite Heq in Hri. pose proof (reach_det _ _ _ _ _ Hri _ _ Hrj). lia.
    - intros y Hy. apply in_map_iff in Hy as (i & <- & _).
      apply in_seq. split; [ lia | apply iter_closed; assumption ].
  Qed.

  Ltac htlab_ne s' := unfold s', has_label; rewrite read_at_write_at_ne; [assumption | induction base; lia].

  (** Pointing any element at a root keeps every element reaching a root. *)
  Lemma Inv_add s x r k dr dx : Inv s -> x < n -> r < n -> is_root s r -> has_label s r dr ->
    Inv (store_add x (mkNode r k (Some dx)) s).
  Proof.
    intros [Hs Hreach] Hx Hrn Hroot Hlabelr. split; [ apply Closed_add; assumption |].
    set (s' := store_add x (mkNode r k (Some dx)) s).
    assert (Hr' : par s' r = r) by (unfold s'; rewrite par_add; destruct (Nat.eqb_spec x r); auto).
    assert (Hx' : exists k d r, reach s' d x k r).
    assert (has_label s' x dx) as Hlabel by (unfold s'; unfold has_label; rewrite read_at_write_at_eq; auto).
    { destruct (Nat.eq_dec r x) as [Heq | Hne].
      - exists 0, dx, x. eapply (reach_root). 
        unfold s'.
        unfold has_label.
        rewrite read_at_write_at_eq.
        reflexivity.
        unfold s'.
        unfold is_root.
        unfold par.
        unfold get.
        rewrite read_at_write_at_eq.
        assumption.
      - exists 1, dr, r. assert (par s' x = r) by (unfold s'; rewrite par_add, Nat.eqb_refl; reflexivity).
        eapply (reach_step s' dr); try assumption; try congruence.
        rewrite H.
        eapply reach_root; try assumption.
        htlab_ne s'.
    }
    intros y Hy. destruct (Hreach y Hy) as (k' & dr' & r' & Hry).
    induction Hry as [y Hlabel | y k' r' Hlabel ? IH];
      (destruct (Nat.eq_dec x y) as [<- | Hne]; [ exact Hx' |]);
      assert (Hpar : par s' y = par s y) by (unfold s'; rewrite par_add, (proj2 (Nat.eqb_neq _ _) Hne); reflexivity).
    - exists 0, dr', y. eapply reach_root; [htlab_ne s' | unfold is_root; rewrite Hpar; assumption].
    - destruct IH as (k'' & dr'' & r'' & IH').
      + apply (Hs _ Hy).
      + exists (S k''), dr'', r''.
        eapply reach_step; unfold not_root in *;
        repeat rewrite Hpar; try assumption.
  Qed.

    Context (f : Forest).

    Let arr : @ST.array ST.model_refs (node T) := ST.MkArrayLoc base n.

    (* An array with base and n represents a set of elements between
       base and n inclusive.

       This means every element of the array is an element of the set, including
       the representative element.
     *)

    Definition in_arr (x : nat) := x < n. 

    (* A function that extracts a list of nodes from range [base, base + n], which
       are how we represent arrays. *)
    Fixpoint list_node_from_arr
      (m : store) (x : nat) (list_ret : list (node T)) : option (list (node T)) :=
      match x with
      | O =>
          match read_at base m with
          | Some val => Some (val :: list_ret)
          | None => None
            end
      | S x' =>
        match read_at (base + x') m with
        | Some val => list_node_from_arr m x' (val :: list_ret)
        | None => None
        end
    end.

    Section StoreRep.

      Context (m : store).

      (** index `i` in `arr` holds node `nod` **)
      Inductive NodeAt : T -> nat -> node T -> Prop :=
      | MkNodeAt (d : T) (i : nat) (nod : node T) : 
        in_arr i ->
        data nod = Some d ->
        cell m i = Some nod ->
        NodeAt d i nod.

      (** index `i` in `arr` represents node and is represented by set `s` that contains it. *)
      Inductive RepElem : nat -> node T ->  L -> Prop :=
      | MkRepElem (d : T) (i : nat) (nod : node T) (s : L) :
        NodeAt d i nod ->
        FunSet.In d s  ->
        RepElem i nod s.

      (** An array of nodes bounded by n is contained
         in a forest f, and its elements are from list ns. *)
      Inductive RepArr : list (node T) -> Forest -> Prop :=
      | MkRepArr (ns : list (node T)) (f : Forest) :
        length ns = n ->
        (forall (i : nat),
           i < n ->
           read_at i m = nth_error ns i) ->
        RepArr ns f. 

      (** Two indices in array have parent-child relationship _directly_.  *)
      Inductive DirectParent : L -> nat * node T -> nat * node T -> Prop := 
      | MkDirectParent (l : L) (x y : nat) (nx ny : node T) :
        RepElem x nx l ->
        RepElem y ny l ->
        parent nx = y -> 
        DirectParent l (x, nx) (y, ny).

      (* Two indices in array form Parent relationship.  *)
      Inductive Parent : L -> nat * node T -> nat * node T -> Prop :=
      | MkParentDirect (l : L) (x y : nat * node T) :
        DirectParent l x y ->
        Parent l x y
      | MkParentRefl (l : L) (x : nat * node T) :
        RepElem (fst x) (snd x) l ->
        parent (snd x) = fst x ->
        Parent l x x 
      | MkParentTrans (l : L) (x y z : (nat * node T)) :
        Parent l x y ->
        Parent l y z ->
        Parent l x z.



    End StoreRep.

    (* node at index i
       parent : p
       rank   : r
       data   : x

       corresponds to:
       set element x;
       stored in set containing p

      *)
    Lemma spec_read m i l nod (Q : store -> node T -> Prop) :
      RepElem m i nod l ->  
      Q m nod ->
      spec (E := exceptE Err) (ST.read_array arr i) m Q.
    Proof.
      intros HRepEl Hq.
      inversion HRepEl. inversion H. subst.
      eapply read_array; try eassumption.
    Qed.


    Example find_sim_rec1 l nod i m :
        RepElem m i nod l ->
        parent nod = i ->
        spec (E := exceptE Err)
          (find_ST_rec arr i) m
          (fun m' r => r = i).
      Proof using Type.
        intros HRepE Hp. inversion HRepE. inversion H. subst. unfold in_arr in H4.
        apply (spec_eutt_rewrite (unfold_find_ST_rec (parent nod) arr)).
        apply spec_bind. eapply read_array; try eassumption. 
        rewrite Nat.eqb_refl.
        apply spec_ret.
        reflexivity.
      Qed.
        
    Lemma find_sim_rec m d x k r (nod : node T) :
        r < n ->
        cell m x = Some nod -> Some d = data nod ->
        reach m d x k r -> 
        Closed m -> 
        Inv m -> 
        x < n ->
        spec (E := exceptE Err) (find_ST_rec arr x) m
          (fun m' r' =>
             r' = r /\ Inv m' /\ par m' r' = r' /\ has_label m' r' d).
      Proof.
        intros Hrlt Hcell Hd.
        induction 1 as [x Hx Hpar | x k r Hpar IH];
          intros Hclos Hinv Hxlt;
          apply (spec_eutt_rewrite (unfold_find_ST_rec _ arr));
          apply spec_bind;
          eapply read_array with (v := nod); eauto;
          unfold has_label in Hpar; unfold is_root,not_root,par,get in Hpar.
          rewrite Hcell in Hpar.
        - 
          rewrite Hpar.
          rewrite Nat.eqb_refl.
          apply spec_ret.
          repeat split; try assumption.
          apply Hinv.
          unfold par. 
          unfold get.
          rewrite Hcell.
          apply Hpar.
        - rewrite Hcell in Hpar.
          destruct (Nat.eqb_neq (parent nod) x) as [_ Hparf].
          rewrite (Hparf Hpar). clear Hparf.
          apply spec_bind.
          replace (parent nod) with (par m x) by (unfold par,get; rewrite Hcell; auto).
          eapply spec_weaken.
          2 : {
            apply IHIH; try assumption.
            - give_up. (* cell m (par m x) = Some nod *)
            - unfold Closed in Hclos. 
              apply (Hclos _ Hxlt).
          }
          intros m' v [Hv [Hinv' [Hparv Hlabel]]].
          apply spec_ret.
          split; [apply Hv |]; repeat split; try assumption.
          + apply Hinv'.
          + specialize (reach_is_root m d (par m x) k r IH) as [ Hparr Hlab].
            unfold Inv in Hinv'.
            destruct Hinv' as [Hclos' Hreach].
            apply Hreach.
          Admitted.
          
          
          

End Closed.     


       

