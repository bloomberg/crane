(** Bottom-up merge sort on lists by a boolean order [leb], after Stdlib's
    [Mergesort], with proofs that [sort] sorts and permutes. *)
From Stdlib Require Import List Permutation Sorted Orders.

Import ListNotations.

(** [leb] relates every two elements one way or the other. *)
Class TotalLeBool {A} (leb : A -> A -> bool) :=
  { leb_total : forall x y, is_true (leb x y) \/ is_true (leb y x) }.

Section compare.

    Context {A : Type}.
    Context (leb : A -> A -> bool).

    #[local] Infix "<=?" := leb (at level 70, no associativity).
    #[local] Coercion is_true : bool >-> Sortclass.

  (** Merge two sorted lists, [l1]'s elements first among equals. *)
  Fixpoint merge l1 l2 :=
    let fix merge_aux l2 :=
    match l1, l2 with
    | [], _ => l2
    | _, [] => l1
    | a1::l1', a2::l2' =>
        if a1 <=? a2 then a1 :: merge l1' l2 else a2 :: merge_aux l2'
    end
    in merge_aux l2.

  (** Push [l] on a stack of sorted lists of doubling lengths, merging like
      a binary carry. *)
  Fixpoint merge_list_to_stack stack l :=
    match stack with
    | [] => [Some l]
    | None :: stack' => Some l :: stack'
    | Some l' :: stack' => None :: merge_list_to_stack stack' (merge l' l)
    end.

  (** Merge the stack into one list. *)
  Fixpoint merge_stack stack :=
    match stack with
    | [] => []
    | None :: stack' => merge_stack stack'
    | Some l :: stack' => merge l (merge_stack stack')
    end.

  (** Push each element of [l] on the stack, then merge it. *)
  Fixpoint iter_merge stack l :=
    match l with
    | [] => merge_stack stack
    | a::l' => iter_merge (merge_list_to_stack stack [a]) l'
    end.

  (** [l] sorted by [leb]. *)
  Definition sort := iter_merge [].



  #[local] Abbreviation Sorted := (LocallySorted leb) (only parsing).

  (** Every list on the stack is sorted. *)
  Fixpoint SortedStack stack :=
    match stack with
    | [] => True
    | None :: stack' => SortedStack stack'
    | Some l :: stack' => Sorted l /\ SortedStack stack'
    end.

  #[local] Ltac invert H := inversion H; subst; clear H.

  (** The stack's lists, concatenated. *)
  Fixpoint flatten_stack (stack : list (option (list A))) :=
    match stack with
    | [] => []
    | None :: stack' => flatten_stack stack'
    | Some l :: stack' => l ++ flatten_stack stack'
    end.

  Context `{HLeb : TotalLeBool A leb}.

  Theorem Sorted_merge : forall l1 l2,
    Sorted l1 -> Sorted l2 -> Sorted (merge l1 l2).
  Proof.
    induction l1; induction l2; intros; simpl; auto.
    destruct (a <=? a0) eqn:Heq1.
    - invert H.
      + simpl. constructor; trivial; rewrite Heq1; constructor.
      + assert (Sorted (merge (b::l) (a0::l2))) by (apply IHl1; auto).
        clear H0 H3 IHl1; simpl in *.
        destruct (b <=? a0); constructor; auto || rewrite Heq1; constructor.
    - assert (a0 <=? a) by
        (destruct (leb_total a0 a) as [H'|H']; trivial || (rewrite Heq1 in H'; inversion H')).
      invert H0.
      + constructor; trivial.
      + assert (Sorted (merge (a::l1) (b::l))) by auto using IHl1.
        clear IHl2; simpl in *.
        destruct (a <=? b); constructor; auto.
  Qed.

  Theorem Permuted_merge : forall l1 l2, Permutation (l1++l2) (merge l1 l2).
  Proof.
    induction l1; simpl merge; intro.
    - assert (forall l, (fix merge_aux (l0 : list A) : list A := l0) l = l)
        as -> by (destruct l; trivial). (* Technical lemma *)
      apply Permutation_refl.
    - induction l2.
      + rewrite app_nil_r. apply Permutation_refl.
      + destruct (a <=? a0).
        * constructor; apply IHl1.
        * apply Permutation_sym, Permutation_cons_app, Permutation_sym, IHl2.
  Qed.

  Theorem Sorted_merge_list_to_stack : forall stack l,
    SortedStack stack -> Sorted l -> SortedStack (merge_list_to_stack stack l).
  Proof.
    induction stack as [|[|]]; intros; simpl.
    - auto.
    - apply IHstack.
      + destruct H as (_,H1). fold SortedStack in H1. auto.
      + apply Sorted_merge; auto; destruct H; auto.
    - auto.
  Qed.

  Theorem Permuted_merge_list_to_stack : forall stack l,
    Permutation (l ++ flatten_stack stack) (flatten_stack (merge_list_to_stack stack l)).
  Proof.
    induction stack as [|[]]; simpl; intros.
    - reflexivity.
    - rewrite app_assoc.
      etransitivity.
      + apply Permutation_app_tail.
        etransitivity.
        * apply Permutation_app_comm.
        * apply Permuted_merge.
      + apply IHstack.
    - reflexivity.
  Qed.

  Theorem Sorted_merge_stack : forall stack,
    SortedStack stack -> Sorted (merge_stack stack).
  Proof.
  induction stack as [|[|]]; simpl; intros.
  - constructor; auto.
  - apply Sorted_merge; tauto.
  - auto.
  Qed.

  Theorem Permuted_merge_stack : forall stack,
    Permutation (flatten_stack stack) (merge_stack stack).
  Proof.
  induction stack as [|[]]; simpl.
  - trivial.
  - transitivity (l ++ merge_stack stack).
    + apply Permutation_app_head; trivial.
    + apply Permuted_merge.
  - assumption.
  Qed.

  Theorem Sorted_iter_merge : forall stack l,
    SortedStack stack -> Sorted (iter_merge stack l).
  Proof.
    intros stack l H; induction l in stack, H |- *; simpl.
    - auto using Sorted_merge_stack.
    - assert (Sorted [a]) by constructor.
      auto using Sorted_merge_list_to_stack.
  Qed.

  Theorem Permuted_iter_merge : forall l stack,
    Permutation (flatten_stack stack ++ l) (iter_merge stack l).
  Proof.
    induction l; simpl; intros.
    - rewrite app_nil_r. apply Permuted_merge_stack.
    - change (a::l) with ([a]++l).
      rewrite app_assoc.
      etransitivity.
      + apply Permutation_app_tail.
        etransitivity.
        * apply Permutation_app_comm.
        * apply Permuted_merge_list_to_stack.
      + apply IHl.
  Qed.

  (** [sort] sorts. *)
  Theorem LocallySorted_sort : forall l, Sorted (sort l).
  Proof.
    intro; apply Sorted_iter_merge. constructor.
  Qed.

  Corollary Sorted_sort : forall l, Sorted.Sorted leb (sort l).
  Proof.
    intro; eapply Sorted_LocallySorted_iff, LocallySorted_sort; auto.
  Qed.

  (** [sort] permutes. *)
  Theorem Permuted_sort : forall l, Permutation l (sort l).
  Proof.
    intros; apply (Permuted_iter_merge l []).
  Qed.

  Corollary StronglySorted_sort : forall l,
    Transitive leb -> StronglySorted leb (sort l).
  Proof.
    auto using Sorted_StronglySorted, Sorted_sort.
  Qed.

End compare.

