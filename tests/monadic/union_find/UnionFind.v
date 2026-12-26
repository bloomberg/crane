(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Union-find (disjoint sets over [0 .. n - 1]), twice.

    Both versions keep a forest in which every element points to a parent and
    roots point to themselves; each node also carries a rank. [find] follows
    parent links to the root and then points every visited node straight at
    it (path compression); [union] links the root of smaller rank under the
    root of larger rank, bumping the rank on a tie (union by rank).

    - [find_ST], [union_ST], [same_ST] work in place on an ST array of
      [(parent, rank)] nodes, extracted to a [std::vector]; each is a C++
      function of its own taking the array. A read or write is
      O(1), so a sequence of [m] operations on [n] elements costs
      O(m α(n)), α the inverse Ackermann function, plus O(n) for [make_ST].
    - [find_fun], [union_fun], [same_fun] are the same algorithm on a
      persistent AVL map ([FMapAVL]) from elements to nodes, where a missing
      element is a root of rank 0, so [empty_uf] is the initial partition.
      A lookup or update costs O(log n), so operations cost O(α(n) log n)
      amortized when the structure is used linearly, and O(log² n) each in
      the worst case (union by rank alone bounds paths by log n).

    [find] recurses on a fuel argument, which is always the element count [n].
    Fuel never runs out: parent links are acyclic and stay within [0 .. n - 1],
    so a path to a root visits fewer than [n] nodes ([find_fun_root] in
    [UnionFindProofs]). The fuel is decremented once per step, so it does not
    change the complexity.

    [UnionFindProofs] shows that [union_find_ST] computes [union_find_fun]. *)

From Stdlib Require Import
  Arith.PeanoNat
  Arith.Wf_nat
  Lia
  List
  MSets
  Structures.OrderedTypeEx
  PrimString
.

From ITree Require Import
  Events.Exception
  ITree
.

From Crane Require Monads.ST.
From Crane Require Import
  Mapping.NatInt
  Monads.Error
  Monads.ITree
.

Import Monads.
Import ListNotations.
Import Bool.
Local Open Scope monad_scope.


(** A node of the forest: its parent, rank, and data. *)
Structure node (el : Type) : Type := mkNode {
    parent : nat;
    rank   : nat;
    data   : option el;  
  }.

Arguments mkNode {el}%_type_scope (parent rank)%_nat_scope data.
Arguments parent {el}%_type_scope n.
Arguments rank {el}%_type_scope n.
Arguments data {el}%_type_scope n.

(** A batch of operations: [Union x y] merges the sets of [x] and [y],
    [Same x y] asks whether they are in the same set. *)
Inductive op : Type :=
| Union (x y : nat)
| Same (x y : nat).

Definition T := nat.

Section Imperative.

  Context {R : ST.Refs}.


  Abbreviation V := (fun _ : nat => node T).
  Abbreviation E0 := (ST.stE R V +' exceptE Err).

  Notation "a ⟦ i ⟧ := v " := (ST.write_array (R := R) (V := V) a i v) (at level 10).
  Set Warnings "-postfix-notation-not-level-1".
  Notation "a ⟦ i ⟧ " := (ST.read_array (R := R) (V := V) a i) (at level 10).


  #[refine] Fixpoint init_ST 
    (a : ST.array (node T))
    (elems : list T)
    (n i : nat) (acc : Acc lt (n - i))
    {struct acc} : itree E0 unit :=
    match Sumbool.sumbool_of_bool (Nat.ltb i n), elems with
    | left Hlt, el :: rest  =>
      a ⟦ i ⟧ := (mkNode i 0 (Some el)) ;;
      init_ST a rest n (S i) (@Acc_inv _ _ _ acc (n - S i) _)
    | left Hlt, [] => failwith "init_ST: not enough elements"
    | right _, _ => Ret tt
    end.
  Proof. apply Nat.ltb_lt in Hlt. lia. Defined.

  (** [Acc_intro_generator] puts [2^10] layers of [Acc_intro] in front of
      [lt_wf], so that [make_ST] also computes in Rocq. *)
  Definition make_ST (n : nat) (elems : list T) : itree E0 (ST.array (node T)) :=
    a <- ST.new_array n (mkNode 0 0 None);;
    init_ST a elems n 0 (Acc_intro_generator 10 lt_wf _);;
    Ret a.

  (** The operations take the array as a section variable rather than as an
      argument of the recursion: see [UnionFind] below. *)
  Section OperationsFuel.

    Context (n : nat) (a : ST.array (node T)).

    Fixpoint find_ST (fuel : nat) (x : nat) : itree E0 nat :=
      match fuel with
      | O => Ret x
      | S fuel' =>
          '(mkNode p k el) <- a⟦x⟧ ;;
          if p =? x then Ret x
          else
            r <- find_ST fuel' p;;
            a ⟦ x ⟧ := (mkNode r k el) ;;
            Ret r
      end.


    Definition union_ST (x y : nat) : itree E0 unit :=
      rx <- find_ST n x;;
      ry <- find_ST n y;;
      if rx =? ry then Ret tt
      else
        '(mkNode px kx ex) <- a⟦rx⟧;;
        '(mkNode py ky ey) <- a⟦ry⟧;;
        if kx <? ky then
          a⟦rx⟧ := (mkNode ry kx ex)
        else
          if ky <? kx then
            a⟦ry⟧ := (mkNode rx ky ey)
          else
            a ⟦ ry ⟧ := (mkNode rx ky ey);;
            a ⟦ rx ⟧ := (mkNode rx (S kx) ex).

    Definition same_ST (x y : nat) : itree E0 bool :=
      rx <- find_ST n x;;
      ry <- find_ST n y;;
      Ret (rx =? ry).

    Fixpoint run_ST (ops : list op) : itree E0 (list bool) :=
      match ops with
      | [] => Ret []
      | Union x y :: ops' => union_ST x y;; run_ST ops'
      | Same x y :: ops' =>
          b <- same_ST x y;;
          bs <- run_ST ops';;
          Ret (b :: bs)
      end.
  End OperationsFuel.

  Compute (seq 0 10).
  (** Answers to the [Same] queries of [ops], on [n] elements. *)
  Definition union_find_ST_fuel
    (n : nat) (ops : list op) : itree E0 (list bool) :=
    let elems := seq 0 n in
    let def := 0 in
    a <- make_ST n elems;;
    run_ST n a ops.

  Section OperationsRec.

    Context (a : ST.array (node T)).

    Definition find_ST_body (x : nat) : itree ((callE nat nat) +' E0) nat :=
      u <- ST.read_array a x;;
      if (parent u) =? x then Ret x
      else
        r <- call (parent u);;
        (* ST.write_array a x (mkNode r (rank T u) (data T u));; TODO: prove with this line included; *)
        Ret r.

    Definition find_ST_rec (x : nat) : itree E0 nat :=
        Eval unfold find_ST_body in (rec find_ST_body x).


    Definition union_ST_rec (x y : nat) : itree E0 unit :=
      rx <- find_ST_rec x;;
      ry <- find_ST_rec y;;
      if rx =? ry then Ret tt
      else
        '(mkNode px kx ex) <- a ⟦rx⟧;;
        '(mkNode py ky ey) <- a ⟦ry⟧;;
        if kx <? ky
        then
          a⟦rx⟧ := (mkNode ry kx ex)
        else
          if ky <? kx
          then
            a⟦ry⟧ := (mkNode rx ky ey)
          else
            a ⟦ ry ⟧ := (mkNode rx ky ey);;
            a ⟦ rx ⟧ := (mkNode rx (S kx) ex).

    Definition same_ST_rec (x y : nat) : itree E0 bool :=
      rx <- find_ST_rec x;;
      ry <- find_ST_rec y;;
      Ret (rx =? ry).

    Fixpoint run_ST_rec (ops : list op) : itree E0 (list bool) :=
      match ops with
      | [] => Ret []
      | Union x y :: ops' => union_ST_rec x y;; run_ST_rec ops'
      | Same x y :: ops' =>
          b <- same_ST_rec x y;;
          bs <- run_ST_rec ops';;
          Ret (b :: bs)
      end.

  End OperationsRec.

  Definition union_find_ST_rec
    (n : nat) (ops : list op) : itree E0 (list bool) :=
    let elems := seq 0 n in
    let def := 0 in
    a <- make_ST n elems;;
    run_ST_rec a ops.

End Imperative.

Module FunSet := MSetList.Make OrdersEx.Nat_as_OT.

Module FunForest := MSetList.Make FunSet. 

Section Functional.

  (* TODO: Might want to make these types opaque as a module. *)
  Definition L := FunSet.t. 
  Definition Forest := FunForest.t.

  Definition mk_set (init : T) : L :=
    FunSet.add init FunSet.empty.

  Definition set_add := FunSet.add.
  Definition set_contains := FunSet.mem.
  Definition set_remove := FunSet.remove.
  Definition cardinal := FunSet.cardinal.

  (** representative element is the
     smallest element of the set.
     Made an option because the set can be empty *)
  Definition repr_elem : L -> option T := FunSet.min_elt.

  (** Given a forest and an element, finds the *largest* set that contains the element. **)
  Definition find_fun (f : Forest) (el : T) : option L :=
    let sets_with_el := FunForest.filter (FunSet.mem el) f in
    FunForest.max_elt sets_with_el.

  Definition union_fun (f : Forest) (x y : T) : option Forest :=
    let x_opt := find_fun f x in
    let y_opt := find_fun f y in 
    match x_opt,y_opt with
    | Some x_l, Some y_l =>
        (* make new set from x_l and y_l *)
        let new_set := FunSet.union x_l y_l in
        (* drop old sets x_l,y_l *)
        let forest_sans_old := FunForest.remove y_l (FunForest.remove x_l f) in
        Some (FunForest.add new_set forest_sans_old)
    | _,_ => None
    end.

  Definition set_eqb : L -> L -> bool := FunSet.equal.

  Definition same_fun (f : Forest) (el1 el2 : T) : bool :=
    let filter_fun (f : L) : bool := FunSet.mem el1 f && FunSet.mem el2 f in
    let forest_with_both :=
      FunForest.filter filter_fun f in
    negb (FunForest.is_empty forest_with_both).


  (* For testing union find, creates a set of sets where
     each set contains one peano nat corresponding to its index in the list. *)
  Fixpoint init_elems (num_elems : nat) (elems: Forest) : Forest :=
   match num_elems with
   | O => elems 
   | S x => init_elems x (FunForest.add (mk_set x) elems)
   end.

  (* runs a set of operations over a forest of sets, using find_fun to lookup
     the largest set containing the element. *)
  Fixpoint run_fun
    (ops : list op)
    (test_list : list bool)
    (f : Forest) {struct ops} : option (list bool * Forest) :=
      match ops with
      | [] => Some (List.rev test_list, f)
      | Union x y :: ops' =>
          match union_fun f x y with
          | Some f' => run_fun ops' test_list f'
          | None => None
          end
      | Same x y :: ops' => 
          let same_result := same_fun f x y in
          run_fun ops' (same_result :: test_list) f
      end.

  Definition union_find_fun (num_elems : nat) (ops : list op) : list bool :=
    let init_elems := init_elems num_elems FunForest.empty in
    match (run_fun ops [] init_elems) with
    | Some (test_list, _) => test_list 
    | None => []
    end.


End Functional.

Module UnionFind.

  (** The ST side is extracted one function per operation: [find_ST],
      [union_ST], [same_ST] and [run_ST] take the array, a
      [std::shared_ptr<std::vector<node>>], by const reference, and write
      its elements through it. *)
  Definition union_find_ST_fuel := @union_find_ST_fuel ST.cpp_refs.

  Definition union_find_ST_rec := @union_find_ST_rec ST.cpp_refs.

  Definition union_find_fun := Eval unfold union_find_fun in union_find_fun.

End UnionFind.

Set Crane Loopify.

Crane Extraction "union_find" UnionFind.
