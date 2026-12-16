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
  FSets.FMapAVL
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
Local Open Scope monad_scope.


(** A node of the forest: its parent, rank, and data. *)
Structure node (el : Type) : Type := mkNode {
    parent : nat;
    rank   : nat;
    data   : el;  
  }.

Arguments mkNode {el}%_type_scope (parent rank)%_nat_scope data.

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
  (* Notation "⟨ p k el ⟩" := (mkNode p k el) (at level 0). *)


  #[refine] Fixpoint init_ST 
    (a : ST.array (node T))
    (elems : list T)
    (n i : nat) (acc : Acc lt (n - i))
    {struct acc} : itree E0 unit :=
    match Sumbool.sumbool_of_bool (Nat.ltb i n), elems with
    | left Hlt, el :: rest  =>
      a ⟦ i ⟧ := (mkNode i 0 el) ;;
      init_ST a rest n (S i) (@Acc_inv _ _ _ acc (n - S i) _)
    | left Hlt, [] => failwith "init_ST: not enough elements"
    | right _, _ => Ret tt
    end.
  Proof. apply Nat.ltb_lt in Hlt. lia. Defined.

  (** [Acc_intro_generator] puts [2^10] layers of [Acc_intro] in front of
      [lt_wf], so that [make_ST] also computes in Rocq. *)
  Definition make_ST (n : nat) (def : T) (elems : list T) : itree E0 (ST.array (node T)) :=
    a <- ST.new_array n (mkNode 0 0 def);;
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

  (** Answers to the [Same] queries of [ops], on [n] elements. *)
  Definition union_find_ST_fuel
    (n : nat) (def : T) (elems : list T)
    (ops : list op) : itree E0 (list bool) :=
    a <- make_ST n def elems;;
    run_ST n a ops.

  Section OperationsRec.

    Context (n : nat) (a : ST.array (node T)).

    Definition find_ST_body (x : nat) : itree ((callE nat nat) +' E0) nat :=
      u <- ST.read_array a x;;
      if (parent T u) =? x then Ret x
      else
        r <- call (parent T u);;
        ST.write_array a x (mkNode r (rank T u) (data T u));;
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

  Definition union_find_ST_rec (n : nat) (def : T) (elems : list T) (ops : list op) : itree E0 (list bool) :=
    a <- make_ST n def elems;;
    run_ST_rec a ops.

End Imperative.

Module NatMap := FMapAVL.Make Nat_as_OT.

Definition uf : Type := NatMap.t (node T).

Definition empty_uf : uf := NatMap.empty (node T).


Definition get (s : uf) (x : nat) : node T :=
  match NatMap.find x s with
  | Some nd => nd
  | None => (mkNode x 0 0)
  end.


Fixpoint find_fun (fuel : nat) (s : uf) (x : nat) : nat * uf :=
  match fuel with
  | O => (x, s)
  | S fuel' =>
      let '(mkNode p k ex) := get s x in
      if p =? x then (x, s)
      else
        let '(r, s') := find_fun fuel' s p in
        (r, NatMap.add x (mkNode r k ex) s')
  end.

Definition union_fun (n : nat) (s : uf) (x y : nat) : uf :=
  let '(rx, s) := find_fun n s x in
  let '(ry, s) := find_fun n s y in
  if rx =? ry then s
  else
    let '(mkNode _ kx ex) := get s rx in
    let '(mkNode _ ky ey) := get s ry in
    if kx <? ky then NatMap.add rx (mkNode ry kx ex) s
    else if ky <? kx then NatMap.add ry (mkNode rx ky ey) s
    else NatMap.add rx (mkNode rx (S kx) ex) (NatMap.add ry (mkNode rx ky ey) s).

Definition same_fun (n : nat) (s : uf) (x y : nat) : bool * uf :=
  let '(rx, s) := find_fun n s x in
  let '(ry, s) := find_fun n s y in
  (rx =? ry, s).

Fixpoint run_fun (n : nat) (s : uf) (ops : list op) {struct ops} : (list bool) * uf :=
  match ops with
  | [] => ([], s)
  | Union x y :: ops' => run_fun n (union_fun n s x y) ops'
  | Same x y :: ops' =>
      let '(b, s) := same_fun n s x y in
      let '(b_sub, s) := run_fun n s ops' in
      (b :: b_sub, s)
  end.


Definition union_find_fun (n : nat) (ops : list op) : list bool :=
  fst (run_fun n empty_uf ops).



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
