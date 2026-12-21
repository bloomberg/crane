(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(*
   STM-based Skip List implementation
   Ported from Haskell's tskiplist package:
   https://hackage.haskell.org/package/tskiplist-1.0.1/docs/Control-Concurrent-STM-SkipList.html

   A skip list is a probabilistic data structure with dictionary operations.
   In contrast to a balanced tree, a skip list does not need any expensive
   rebalancing operation, making it suitable for concurrent programming.

   Reference: William Pugh. Skip Lists: A Probabilistic Alternative to Balanced Trees.

   Implementation note: Since Rocq's positivity checker doesn't allow recursive
   types through TVar, we use an axiomatized Node type that extracts to C++
   shared_ptr-based nodes.
*)

From Crane Require Mapping.Descriptor Mapping.Cpp.
From Corelib Require PrimString.
From Stdlib Require List.
From Stdlib Require Import List Bool Arith Program.Wf Lia.
From Crane Require Extraction.
From Crane Require Import Mapping.BDE Mapping.BDE.NatInt Monad.ITree Mapping.BDE.IO.
From Crane Require Monad.STM.
From Corelib Require Import PrimInt63.
Import Crane.Mapping.Descriptor Crane.Mapping.Cpp.
Import PrimString.PStringNotations.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

Import ListNotations.
Set Implicit Arguments.

(** The skip list's own TVars hold numbers (its level and length); its
    nodes are axiomatised below.  Like every STM program it is polymorphic
    in its TVars [R]. *)
Notation TV := (fun _ : nat => nat).
(** The events of a transaction. *)
Notation stmE R := (STM.stmE R TV).
(** The events of a program that runs transactions. *)
Notation stmIO R := (STM.runStmE R TV).

(* ========================================================================= *)
(*                              Configuration                                *)
(* ========================================================================= *)

(* Maximum number of levels - supports up to 2^16 elements efficiently *)
Definition max_levels : nat := 16.

#[global] Instance max_levels_mapping : OperationMapping (Ref (@max_levels)) :=
  pure_cpp [] []
    (Structured (Verbatim "16u")).

(* ========================================================================= *)
(*                         Random Level Generation                           *)
(* ========================================================================= *)

(* Axiom for random number generation *)
Module RandomAxioms.
  Axiom irandom_int : int -> ioE int.
End RandomAxioms.

Crane Extract Skip Module RandomAxioms.
Import RandomAxioms.

Definition random_int (bound : int) : itree ioE int := ITree.trigger (irandom_int bound).

#[global] Instance random_int_mapping : OperationMapping (Ref (@random_int)) :=
  effect_cpp ["cstdlib"] ["bound"]
    (Expr "(std::rand() % %arg(bound))").

(* Choose a random level for a new node *)
Fixpoint choose_level_aux (fuel : nat) (acc : nat) (maxLvl : nat) : itree ioE nat :=
  match fuel with
  | O => Ret acc
  | S fuel' =>
      if Nat.leb maxLvl acc then Ret acc
      else
        r <- random_int 100%int63 ;;
        if ltb r 50%int63 then
          choose_level_aux fuel' (S acc) maxLvl
        else
          Ret acc
  end.

Definition choose_level : itree ioE nat := choose_level_aux max_levels 0 max_levels.

Module SkipList.

(* ========================================================================= *)
(*                     Axiomatized Node Type                                 *)
(* ========================================================================= *)

(* Since Rocq doesn't allow recursive types through TVar, we axiomatize
   the node structure and provide extraction rules to C++. *)

Module NodeAxioms.
  (* NodeRef is a reference to a node - extracted to shared_ptr<Node<K,V>> *)
  Axiom NodeRef : Type -> Type -> Type.

  (* Node operations *)
  Axiom inew_node : forall {R : STM.TVars} {K V : Type}, K -> V -> nat -> (stmE R) (NodeRef K V).
  Axiom iget_key : forall {K V : Type}, NodeRef K V -> K.
  Axiom iread_value : forall {R : STM.TVars} {K V : Type}, NodeRef K V -> (stmE R) V.
  Axiom iwrite_value : forall {R : STM.TVars} {K V : Type}, NodeRef K V -> V -> (stmE R) unit.
  Axiom iget_level : forall {K V : Type}, NodeRef K V -> nat.
  Axiom iread_next : forall {R : STM.TVars} {K V : Type}, NodeRef K V -> nat -> (stmE R) (option (NodeRef K V)).
  Axiom iwrite_next : forall {R : STM.TVars} {K V : Type}, NodeRef K V -> nat -> option (NodeRef K V) -> (stmE R) unit.
End NodeAxioms.

Crane Extract Skip Module NodeAxioms.
Import NodeAxioms.

(* Wrap axioms in STM monad *)
Definition new_node {R : STM.TVars} {K V : Type} (k : K) (v : V) (level : nat) : itree (stmE R) (NodeRef K V) :=
  ITree.trigger (inew_node k v level).

Definition get_key {K V : Type} (n : NodeRef K V) : K := iget_key n.

Definition read_value {R : STM.TVars} {K V : Type} (n : NodeRef K V) : itree (stmE R) V :=
  ITree.trigger (iread_value n).

Definition write_value {R : STM.TVars} {K V : Type} (n : NodeRef K V) (v : V) : itree (stmE R) unit :=
  ITree.trigger (iwrite_value n v).

Definition get_level {K V : Type} (n : NodeRef K V) : nat := iget_level n.

Definition read_next {R : STM.TVars} {K V : Type} (n : NodeRef K V) (level : nat) : itree (stmE R) (option (NodeRef K V)) :=
  ITree.trigger (iread_next n level).

Definition write_next {R : STM.TVars} {K V : Type} (n : NodeRef K V) (level : nat) (next : option (NodeRef K V)) : itree (stmE R) unit :=
  ITree.trigger (iwrite_next n level next).

(* Find predecessor at a given level *)
(* The function is defined with fuel for Rocq's termination checker. *)

(* Sufficient fuel for any reasonable skip list traversal *)
Definition find_pred_fuel : nat := 10000.
#[global] Instance find_pred_fuel_mapping : OperationMapping (Ref (@find_pred_fuel)) :=
  pure_cpp [] []
    (Structured (Verbatim "10000u")).

(* ========================================================================= *)
(*                     Path Type (extracts to fixed array)                   *)
(* ========================================================================= *)

(* Path stores predecessors at each level - extracts to std::array for efficiency *)
Module PathAxioms.
  Axiom Path : Type -> Type -> Type.
  Axiom iempty_path : forall {R : STM.TVars} {K V : Type}, (stmE R) (Path K V).
  Axiom iset_path : forall {R : STM.TVars} {K V : Type}, Path K V -> nat -> NodeRef K V -> (stmE R) unit.
  Axiom iget_path : forall {R : STM.TVars} {K V : Type}, Path K V -> nat -> (stmE R) (NodeRef K V).
End PathAxioms.

Crane Extract Skip Module PathAxioms.
Import PathAxioms.

Definition empty_path {R : STM.TVars} {K V : Type} : itree (stmE R) (Path K V) := ITree.trigger (@iempty_path R K V).
Definition set_path {R : STM.TVars} {K V : Type} (p : Path K V) (lvl : nat) (n : NodeRef K V) : itree (stmE R) unit :=
  ITree.trigger (iset_path p lvl n).
Definition get_path {R : STM.TVars} {K V : Type} (p : Path K V) (lvl : nat) : itree (stmE R) (NodeRef K V) :=
  ITree.trigger (iget_path p lvl).

#[global] Instance path_mapping (A0 : Type) (A1 : Type) : TypeMapping (Path A0 A1) :=
  value_type ["skipnode.h"] (Apply "SkipPath" [TypeArg (SourceType A0); TypeArg (SourceType A1)]) UnknownCopy.
#[global] Instance empty_path_mapping : OperationMapping (Ref (@empty_path)) :=
  effect_cpp [] []
    (Expr "SkipPath<%t0, %t1>{}").
#[global] Instance set_path_mapping : OperationMapping (Ref (@set_path)) :=
  effect_cpp [] ["p"; "lvl"; "n"]
    (Structured (Method (Arg "p") "set" [Arg "lvl"; Arg "n"])).
#[global] Instance get_path_mapping : OperationMapping (Ref (@get_path)) :=
  effect_cpp [] ["p"; "lvl"]
    (Structured (Method (Arg "p") "get" [Arg "lvl"])).

Fixpoint find_pred_go {R : STM.TVars} {K V : Type} (lt_k : K -> K -> bool)
  (fuel : nat) (curr : NodeRef K V) (target : K) (level : nat)
  : itree (stmE R) (NodeRef K V) :=
  match fuel with
  | O => Ret curr  (* Should never happen with sufficient fuel *)
  | S fuel' =>
      nextOpt <- read_next curr level ;;
      match nextOpt with
      | None => Ret curr
      | Some next =>
          if lt_k (get_key next) target then
            find_pred_go lt_k fuel' next target level
          else
            Ret curr
      end
  end.

Definition find_pred {R : STM.TVars} {K V : Type} (lt_k : K -> K -> bool) (curr : NodeRef K V) (target : K) (level : nat)
  : itree (stmE R) (NodeRef K V) :=
  find_pred_go lt_k find_pred_fuel curr target level.

(* Extraction rules for Node operations *)
#[global] Instance node_ref_mapping (A0 : Type) (A1 : Type) : TypeMapping (NodeRef A0 A1) :=
  value_type ["skipnode.h"] (Apply "bsl::shared_ptr" [TypeArg (Apply "SkipNode" [TypeArg (SourceType A0); TypeArg (SourceType A1)])]) UnknownCopy.
#[global] Instance new_node_mapping : OperationMapping (Ref (@new_node)) :=
  effect_cpp [] ["k"; "v"; "level"]
    (Expr "SkipNode<%t0, %t1>::create(%arg(k), %arg(v), %arg(level))").
#[global] Instance get_key_mapping : OperationMapping (Ref (@get_key)) :=
  pure_cpp [] ["n"]
    (Expr "%arg(n)->key").
#[global] Instance read_value_mapping : OperationMapping (Ref (@read_value)) :=
  effect_cpp [] ["n"]
    (Expr "stm::readTVar<%t1>(%arg(n)->value)").
#[global] Instance write_value_mapping : OperationMapping (Ref (@write_value)) :=
  effect_cpp [] ["n"; "v"]
    (Expr "stm::writeTVar<%t1>(%arg(n)->value, %arg(v))").
#[global] Instance get_level_mapping : OperationMapping (Ref (@get_level)) :=
  pure_cpp [] ["n"]
    (Expr "%arg(n)->level").
(* Read returns shared_ptr, convert to optional for Rocq's option type *)
#[global] Instance read_next_mapping : OperationMapping (Ref (@read_next)) :=
  effect_cpp [] ["n"; "level"]
    (Expr "ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<%t0, %t1>>>(%arg(n)->forward[%arg(level)]))").
(* Write takes optional, convert to shared_ptr (None -> nullptr) *)
#[global] Instance write_next_mapping : OperationMapping (Ref (@write_next)) :=
  effect_cpp [] ["n"; "level"; "next"]
    (Expr "stm::writeTVar<bsl::shared_ptr<SkipNode<%t0, %t1>>>(%arg(n)->forward[%arg(level)], opt_to_ptr(%arg(next)))").

(* ========================================================================= *)
(*                            Skip List Structure                            *)
(* ========================================================================= *)

(* Pair/PairHandle - reference to a node in the list (matches BDE's SkipListPair) *)
(* In our STM context, NodeRef (shared_ptr) serves as the pair reference *)
Definition Pair (K V : Type) := NodeRef K V.

#[global] Instance pair_mapping (K V : Type) : TypeMapping (Pair K V) :=
  value_type ["skipnode.h"] (Apply "bsl::shared_ptr" [TypeArg (Apply "SkipNode" [TypeArg (SourceType K); TypeArg (SourceType V)])]) UnknownCopy.

Record SkipList (R : STM.TVars) (K V : Type) := mkSkipList {
  sl_head     : NodeRef K V;      (* Sentinel head node *)
  sl_max_level : nat;              (* Maximum allowed levels *)
  sl_level    : @STM.tvar R nat;            (* Current highest level in use *)
  sl_length   : @STM.tvar R nat             (* Number of elements in the list *)
}.

Arguments mkSkipList {R K V} _ _ _ _.
Arguments sl_head {R K V} _.
Arguments sl_max_level {R K V} _.
Arguments sl_level {R K V} _.
Arguments sl_length {R K V} _.

(* ========================================================================= *)
(*                           Core Operations                                 *)
(* ========================================================================= *)

Section Operations.
Context {R : STM.TVars}.

Variable K V : Type.
Variable lt_k : K -> K -> bool.   (* less-than comparison on keys *)
Variable eq_k : K -> K -> bool.   (* equality on keys *)

(* Collect update path from current level down to 0 *)
(* Uses Path (fixed-size array) for efficiency *)
Fixpoint find_path_aux (curr : NodeRef K V) (target : K) (level : nat)
  (path : Path K V) : itree (stmE R) (Path K V) :=
  pred <- find_pred lt_k curr target level ;;
  set_path path level pred ;;
  match level with
  | O => Ret path
  | S level' => find_path_aux pred target level' path
  end.

Definition find_path (sl : SkipList R K V) (target : K) : itree (stmE R) (Path K V) :=
  lvl <- STM.read_tvar (sl_level sl) ;;
  path <- empty_path ;;
  find_path_aux (sl_head sl) target lvl path.

(* ------------------------------------------------------------------------ *)
(*                              lookup                                      *)
(* ------------------------------------------------------------------------ *)

Definition lookup (k : K) (sl : SkipList R K V) : itree (stmE R) (option V) :=
  path <- find_path sl k ;;
  pred0 <- get_path path 0 ;;
  nextOpt <- read_next pred0 0 ;;
  match nextOpt with
  | None => Ret None
  | Some node =>
      if eq_k (get_key node) k then
        v <- read_value node ;;
        Ret (Some v)
      else
        Ret None
  end.

(* ------------------------------------------------------------------------ *)
(*                              insert                                      *)
(* ------------------------------------------------------------------------ *)

(* Link new node at one level *)
Definition link_at_level (pred new_node : NodeRef K V) (level : nat) : itree (stmE R) unit :=
  oldNext <- read_next pred level ;;
  write_next pred level (Some new_node) ;;
  write_next new_node level oldNext.

(* Link at all levels from nodeLevel down to 0 *)
Fixpoint link_node_aux (path : Path K V) (head : NodeRef K V) (new_node : NodeRef K V) (level : nat)
  : itree (stmE R) unit :=
  pred <- get_path path level ;;
  (* If path doesn't have this level (returns null), use head *)
  let actualPred := pred in (* Path always returns head for unset levels *)
  link_at_level actualPred new_node level ;;
  match level with
  | O => Ret tt
  | S level' => link_node_aux path head new_node level'
  end.

(* Ensure path has head node for levels above what find_path found *)
(* Fills from level down to maxLevel (inclusive) *)
Fixpoint extend_path_aux (path : Path K V) (head : NodeRef K V) (level : nat) (maxLevel : nat) : itree (stmE R) unit :=
  match level with
  | O => set_path path 0 head
  | S level' =>
      set_path path level head ;;
      (* Continue recursing while level > maxLevel (i.e., level' >= maxLevel) *)
      if Nat.leb maxLevel level' then
        extend_path_aux path head level' maxLevel
      else
        Ret tt
  end.

Definition extend_path (path : Path K V) (head : NodeRef K V) (needed : nat) (currentMax : nat) : itree (stmE R) unit :=
  (* Fill levels from currentMax+1 up to needed-1 with head *)
  (* If needed <= currentMax + 1, there are no new levels to fill *)
  if Nat.leb needed (S currentMax) then Ret tt
  else
    (* Set levels from needed-1 down to currentMax+1 *)
    extend_path_aux path head (needed - 1) (currentMax + 1).

Definition link_node (path : Path K V) (head : NodeRef K V) (new_node : NodeRef K V) : itree (stmE R) unit :=
  let lvl := get_level new_node in
  link_node_aux path head new_node lvl.

Definition insert (k : K) (v : V) (sl : SkipList R K V) (newLevel : nat) : itree (stmE R) unit :=
  path <- find_path sl k ;;
  curLvl <- STM.read_tvar (sl_level sl) ;;
  (* Extend path with head for levels above current sl_level *)
  extend_path path (sl_head sl) (S newLevel) curLvl ;;
  pred0 <- get_path path 0 ;;
  nextOpt <- read_next pred0 0 ;;
  match nextOpt with
  | Some existing =>
      if eq_k (get_key existing) k then
        write_value existing v
      else
        newN <- new_node k v newLevel ;;
        link_node path (sl_head sl) newN ;;
        (if Nat.ltb curLvl newLevel then
          STM.write_tvar (sl_level sl) newLevel
        else
          Ret tt)
  | None =>
      newN <- new_node k v newLevel ;;
      link_node path (sl_head sl) newN ;;
      (if Nat.ltb curLvl newLevel then
        STM.write_tvar (sl_level sl) newLevel
      else
        Ret tt)
  end.

(* ------------------------------------------------------------------------ *)
(*                              remove                                      *)
(* ------------------------------------------------------------------------ *)

Definition unlink_at_level (pred target : NodeRef K V) (level : nat) : itree (stmE R) unit :=
  targetNext <- read_next target level ;;
  write_next pred level targetNext.

Fixpoint unlink_node_aux (path : Path K V) (target : NodeRef K V) (level : nat)
  : itree (stmE R) unit :=
  pred <- get_path path level ;;
  unlink_at_level pred target level ;;
  match level with
  | O => Ret tt
  | S level' => unlink_node_aux path target level'
  end.

Definition unlink_node (path : Path K V) (target : NodeRef K V) : itree (stmE R) unit :=
  let lvl := get_level target in
  unlink_node_aux path target lvl.

Definition remove (k : K) (sl : SkipList R K V) : itree (stmE R) unit :=
  path <- find_path sl k ;;
  pred0 <- get_path path 0 ;;
  nextOpt <- read_next pred0 0 ;;
  match nextOpt with
  | Some node =>
      if eq_k (get_key node) k then
        curLvl <- STM.read_tvar (sl_level sl) ;;
        (* Extend path for the target node's level *)
        extend_path path (sl_head sl) (S (get_level node)) curLvl ;;
        unlink_node path node
      else
        Ret tt
  | None => Ret tt
  end.

(* ------------------------------------------------------------------------ *)
(*                              minimum                                     *)
(* ------------------------------------------------------------------------ *)

Definition minimum (sl : SkipList R K V) : itree (stmE R) (option (K * V)) :=
  firstOpt <- read_next (sl_head sl) 0 ;;
  match firstOpt with
  | None => Ret None
  | Some node =>
      v <- read_value node ;;
      Ret (Some (get_key node, v))
  end.

(* ------------------------------------------------------------------------ *)
(*                              member                                      *)
(* ------------------------------------------------------------------------ *)

(* Fast traversal without building path - just finds if key exists *)
Fixpoint find_key_aux (curr : NodeRef K V) (target : K) (level : nat) : itree (stmE R) bool :=
  pred <- find_pred lt_k curr target level ;;
  match level with
  | O =>
      nextOpt <- read_next pred 0 ;;
      match nextOpt with
      | None => Ret false
      | Some node => Ret (eq_k (get_key node) target)
      end
  | S level' => find_key_aux pred target level'
  end.

Definition member_fast (k : K) (sl : SkipList R K V) : itree (stmE R) bool :=
  lvl <- STM.read_tvar (sl_level sl) ;;
  find_key_aux (sl_head sl) k lvl.

(* Original member using lookup - kept for compatibility *)
(* Note: Inlined body to avoid extraction bug with simple function aliases *)
Definition member (k : K) (sl : SkipList R K V) : itree (stmE R) bool :=
  lvl <- STM.read_tvar (sl_level sl) ;;
  find_key_aux (sl_head sl) k lvl.

(* ========================================================================= *)
(*                     BDE-Compatible Operations                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------ *)
(*                         is_empty / length                                  *)
(* ------------------------------------------------------------------------ *)

Definition is_empty (sl : SkipList R K V) : itree (stmE R) bool :=
  firstOpt <- read_next (sl_head sl) 0 ;;
  Ret (match firstOpt with None => true | Some _ => false end).

(* Walk the list to count elements — O(n) but avoids a shared TVar *)
Fixpoint length_aux (fuel : nat) (node : option (NodeRef K V)) (acc : nat) : itree (stmE R) nat :=
  match fuel with
  | O => Ret acc
  | S fuel' =>
      match node with
      | None => Ret acc
      | Some n =>
          nextOpt <- read_next n 0 ;;
          length_aux fuel' nextOpt (S acc)
      end
  end.

Definition length (sl : SkipList R K V) : itree (stmE R) nat :=
  firstOpt <- read_next (sl_head sl) 0 ;;
  length_aux find_pred_fuel firstOpt 0.

(* ------------------------------------------------------------------------ *)
(*                    exists (BDE naming for member)                         *)
(* ------------------------------------------------------------------------ *)

Definition exists_ (k : K) (sl : SkipList R K V) : itree (stmE R) bool :=
  lvl <- STM.read_tvar (sl_level sl) ;;
  find_key_aux (sl_head sl) k lvl.

(* ------------------------------------------------------------------------ *)
(*                         front / back                                      *)
(* ------------------------------------------------------------------------ *)

(* front - Load reference to first item. Returns None if empty. *)
Definition front (sl : SkipList R K V) : itree (stmE R) (option (Pair K V)) :=
  read_next (sl_head sl) 0.

(* back - Load reference to last item. Requires traversing the list. *)
(* Uses fuel-based traversal to find the last element *)
Fixpoint find_last_aux (fuel : nat) (curr : NodeRef K V) : itree (stmE R) (option (NodeRef K V)) :=
  match fuel with
  | O => Ret (Some curr)
  | S fuel' =>
      nextOpt <- read_next curr 0 ;;
      match nextOpt with
      | None => Ret (Some curr)
      | Some next => find_last_aux fuel' next
      end
  end.

Definition back (sl : SkipList R K V) : itree (stmE R) (option (Pair K V)) :=
  firstOpt <- read_next (sl_head sl) 0 ;;
  match firstOpt with
  | None => Ret None
  | Some first => find_last_aux find_pred_fuel first
  end.

(* ------------------------------------------------------------------------ *)
(*                              pop_front                                     *)
(* ------------------------------------------------------------------------ *)

(* Helper to unlink first node from head at levels 0..lvl.
   Since the front node is always head's direct successor at every level it
   occupies, we can skip the conditional check and just splice at each level. *)
Fixpoint unlink_first_from_head (head node : NodeRef K V) (lvl : nat) : itree (stmE R) unit :=
  nodeNext <- read_next node lvl ;;
  write_next head lvl nodeNext ;;
  match lvl with
  | O => Ret tt
  | S lvl' => unlink_first_from_head head node lvl'
  end.

(* Remove and return the first item from the list *)
Definition pop_front (sl : SkipList R K V) : itree (stmE R) (option (K * V)) :=
  firstOpt <- read_next (sl_head sl) 0 ;;
  match firstOpt with
  | None => Ret None
  | Some node =>
      unlink_first_from_head (sl_head sl) node (get_level node) ;;
      v <- read_value node ;;
      Ret (Some (get_key node, v))
  end.

(* ------------------------------------------------------------------------ *)
(*                              remove_all                                    *)
(* ------------------------------------------------------------------------ *)

(* Helper to unlink a node at levels 0..lvl from head.
   Only iterates through the node's actual levels. *)
Fixpoint unlink_node_at_all_levels (head node : NodeRef K V) (lvl : nat) : itree (stmE R) unit :=
  nodeNext <- read_next node lvl ;;
  write_next head lvl nodeNext ;;
  match lvl with
  | O => Ret tt
  | S lvl' => unlink_node_at_all_levels head node lvl'
  end.

(* Remove all items from the list - uses accumulator for tail-call optimization *)
Fixpoint remove_all_aux (fuel : nat) (head : NodeRef K V) (acc : nat) : itree (stmE R) nat :=
  match fuel with
  | O => Ret acc
  | S fuel' =>
      firstOpt <- read_next head 0 ;;
      match firstOpt with
      | None => Ret acc
      | Some node =>
          unlink_node_at_all_levels head node (get_level node) ;;
          remove_all_aux fuel' head (S acc)
      end
  end.

Definition remove_all (sl : SkipList R K V) : itree (stmE R) nat :=
  count <- remove_all_aux find_pred_fuel (sl_head sl) 0 ;;
  STM.write_tvar (sl_level sl) 0 ;;
  Ret count.

(* ------------------------------------------------------------------------ *)
(*                              add / add_unique                              *)
(* ------------------------------------------------------------------------ *)

(* add - Add key/data pair to the list (allows duplicates) - renamed from insert *)
Definition add (k : K) (v : V) (sl : SkipList R K V) (newLevel : nat) : itree (stmE R) unit :=
  path <- find_path sl k ;;
  curLvl <- STM.read_tvar (sl_level sl) ;;
  extend_path path (sl_head sl) (S newLevel) curLvl ;;
  pred0 <- get_path path 0 ;;
  nextOpt <- read_next pred0 0 ;;
  match nextOpt with
  | Some existing =>
      if eq_k (get_key existing) k then
        write_value existing v
      else
        newN <- new_node k v newLevel ;;
        link_node path (sl_head sl) newN ;;
        (if Nat.ltb curLvl newLevel then
          STM.write_tvar (sl_level sl) newLevel
        else
          Ret tt)
  | None =>
      newN <- new_node k v newLevel ;;
      link_node path (sl_head sl) newN ;;
      (if Nat.ltb curLvl newLevel then
        STM.write_tvar (sl_level sl) newLevel
      else
        Ret tt)
  end.

(* add_unique - Add only if key doesn't already exist. Returns true on success. *)
Definition add_unique (k : K) (v : V) (sl : SkipList R K V) (newLevel : nat) : itree (stmE R) bool :=
  path <- find_path sl k ;;
  curLvl <- STM.read_tvar (sl_level sl) ;;
  extend_path path (sl_head sl) (S newLevel) curLvl ;;
  pred0 <- get_path path 0 ;;
  nextOpt <- read_next pred0 0 ;;
  match nextOpt with
  | Some existing =>
      if eq_k (get_key existing) k then
        Ret false
      else
        newN <- new_node k v newLevel ;;
        link_node path (sl_head sl) newN ;;
        (if Nat.ltb curLvl newLevel then
          STM.write_tvar (sl_level sl) newLevel
        else
          Ret tt) ;;
        Ret true
  | None =>
      newN <- new_node k v newLevel ;;
      link_node path (sl_head sl) newN ;;
      (if Nat.ltb curLvl newLevel then
        STM.write_tvar (sl_level sl) newLevel
      else
        Ret tt) ;;
      Ret true
  end.

(* ------------------------------------------------------------------------ *)
(*                              find                                         *)
(* ------------------------------------------------------------------------ *)

(* find - Find element by key and return reference to the pair *)
Definition find (k : K) (sl : SkipList R K V) : itree (stmE R) (option (Pair K V)) :=
  path <- find_path sl k ;;
  pred0 <- get_path path 0 ;;
  nextOpt <- read_next pred0 0 ;;
  match nextOpt with
  | None => Ret None
  | Some node =>
      if eq_k (get_key node) k then
        Ret (Some node)
      else
        Ret None
  end.

(* ------------------------------------------------------------------------ *)
(*                          next / previous                                  *)
(* ------------------------------------------------------------------------ *)

(* next - Get the next element after the given pair *)
Definition next (pair : Pair K V) : itree (stmE R) (option (Pair K V)) :=
  read_next pair 0.

(* previous - Get the previous element before the given pair *)
(* Note: This requires traversing from the head, as skip lists don't have back pointers *)
Fixpoint find_prev_aux (fuel : nat) (curr prev : NodeRef K V) (target : K) : itree (stmE R) (option (NodeRef K V)) :=
  match fuel with
  | O => Ret None
  | S fuel' =>
      nextOpt <- read_next curr 0 ;;
      match nextOpt with
      | None => Ret None
      | Some next =>
          if eq_k (get_key next) target then
            Ret (Some curr)
          else
            find_prev_aux fuel' next curr target
      end
  end.

Definition previous (pair : Pair K V) (sl : SkipList R K V) : itree (stmE R) (option (Pair K V)) :=
  (* Check if pair is the first element *)
  firstOpt <- read_next (sl_head sl) 0 ;;
  match firstOpt with
  | None => Ret None
  | Some first =>
      if eq_k (get_key first) (get_key pair) then
        Ret None  (* pair is at front, no previous *)
      else
        find_prev_aux find_pred_fuel first (sl_head sl) (get_key pair)
  end.

(* ------------------------------------------------------------------------ *)
(*                    find_lower_bound / find_upper_bound                        *)
(* ------------------------------------------------------------------------ *)

(* find_lower_bound - Find first element whose key is not less than given key *)
Definition find_lower_bound (k : K) (sl : SkipList R K V) : itree (stmE R) (option (Pair K V)) :=
  path <- find_path sl k ;;
  pred0 <- get_path path 0 ;;
  nextOpt <- read_next pred0 0 ;;
  match nextOpt with
  | None => Ret None
  | Some node =>
      (* node's key is >= k (since pred's key < k and node is next) *)
      Ret (Some node)
  end.

(* find_upper_bound - Find first element whose key is greater than given key *)
Definition find_upper_bound (k : K) (sl : SkipList R K V) : itree (stmE R) (option (Pair K V)) :=
  path <- find_path sl k ;;
  pred0 <- get_path path 0 ;;
  nextOpt <- read_next pred0 0 ;;
  match nextOpt with
  | None => Ret None
  | Some node =>
      if eq_k (get_key node) k then
        (* Key matches, need to get the next one *)
        read_next node 0
      else
        (* Key is already greater *)
        Ret (Some node)
  end.

(* ------------------------------------------------------------------------ *)
(*                            remove (by pair)                               *)
(* ------------------------------------------------------------------------ *)

(* remove_pair - Remove element identified by a Pair reference *)
Definition remove_pair (pair : Pair K V) (sl : SkipList R K V) : itree (stmE R) bool :=
  let k := get_key pair in
  path <- find_path sl k ;;
  curLvl <- STM.read_tvar (sl_level sl) ;;
  pred0 <- get_path path 0 ;;
  nextOpt <- read_next pred0 0 ;;
  match nextOpt with
  | Some node =>
      if eq_k (get_key node) k then
        extend_path path (sl_head sl) (S (get_level node)) curLvl ;;
        unlink_node path node ;;
        Ret true
      else
        Ret false
  | None => Ret false
  end.

(* ------------------------------------------------------------------------ *)
(*                          Pair accessors                                   *)
(* ------------------------------------------------------------------------ *)

(* key - Get the key from a pair *)
Definition key (pair : Pair K V) : K := get_key pair.

(* data - Get the data from a pair *)
Definition data (pair : Pair K V) : itree (stmE R) V := read_value pair.

End Operations.

(* ========================================================================= *)
(*                    BDE-Compatible Type Signatures                         *)
(* ========================================================================= *)

(* Status codes matching bdlcc::SkipList *)
Definition e_success   : nat := 0.
Definition e_not_found : nat := 1.
Definition e_duplicate : nat := 2.
Definition e_invalid   : nat := 3.

(* These operations match BDE's type signatures as closely as possible:
   - Return status codes (nat) instead of option types
   - Return pairs (status, result) to simulate output parameters
   - Include newFrontFlag where BDE has it
*)

Section BDECompatible.
Context {R : STM.TVars}.

Variable K V : Type.
Variable lt_k : K -> K -> bool.
Variable eq_k : K -> K -> bool.

(* ------------------------------------------------------------------------ *)
(*  int add(PairHandle *result, const KEY& key, const DATA& data,           *)
(*          bool *newFrontFlag = 0);                                        *)
(*  Returns: (result, newFrontFlag)                                         *)
(* ------------------------------------------------------------------------ *)

Definition bde_add (key : K) (data : V) (sl : SkipList R K V) (level : nat)
  : itree (stmE R) (Pair K V * bool) :=
  path <- find_path lt_k sl key ;;
  curLvl <- STM.read_tvar (sl_level sl) ;;
  extend_path path (sl_head sl) (S level) curLvl ;;
  (* Check if this will be at front *)
  curFront <- read_next (sl_head sl) 0 ;;
  let isNewFront := match curFront with
                    | None => true
                    | Some frontNode => lt_k key (get_key frontNode)
                    end in
  pred0 <- get_path path 0 ;;
  nextOpt <- read_next pred0 0 ;;
  match nextOpt with
  | Some existing =>
      if eq_k (get_key existing) key then
        write_value existing data ;;
        Ret (existing, false)  (* Update existing, not new front *)
      else
        newN <- new_node key data level ;;
        link_node path (sl_head sl) newN ;;
        (if Nat.ltb curLvl level then
          STM.write_tvar (sl_level sl) level
        else
          Ret tt) ;;
        Ret (newN, isNewFront)
  | None =>
      newN <- new_node key data level ;;
      link_node path (sl_head sl) newN ;;
      (if Nat.ltb curLvl level then
        STM.write_tvar (sl_level sl) level
      else
        Ret tt) ;;
      Ret (newN, isNewFront)
  end.

(* ------------------------------------------------------------------------ *)
(*  int add_unique(PairHandle *result, const KEY& key, const DATA& data,     *)
(*                bool *newFrontFlag = 0);                                  *)
(*  Returns: (status, result_opt, newFrontFlag)                             *)
(*  status = e_success (0) or e_duplicate (2)                               *)
(* ------------------------------------------------------------------------ *)

Definition bde_add_unique (key : K) (data : V) (sl : SkipList R K V) (level : nat)
  : itree (stmE R) (nat * option (Pair K V) * bool) :=
  path <- find_path lt_k sl key ;;
  curLvl <- STM.read_tvar (sl_level sl) ;;
  extend_path path (sl_head sl) (S level) curLvl ;;
  curFront <- read_next (sl_head sl) 0 ;;
  let isNewFront := match curFront with
                    | None => true
                    | Some frontNode => lt_k key (get_key frontNode)
                    end in
  pred0 <- get_path path 0 ;;
  nextOpt <- read_next pred0 0 ;;
  match nextOpt with
  | Some existing =>
      if eq_k (get_key existing) key then
        Ret (e_duplicate, None, false)
      else
        newN <- new_node key data level ;;
        link_node path (sl_head sl) newN ;;
        (if Nat.ltb curLvl level then
          STM.write_tvar (sl_level sl) level
        else
          Ret tt) ;;
        Ret (e_success, Some newN, isNewFront)
  | None =>
      newN <- new_node key data level ;;
      link_node path (sl_head sl) newN ;;
      (if Nat.ltb curLvl level then
        STM.write_tvar (sl_level sl) level
      else
        Ret tt) ;;
      Ret (e_success, Some newN, isNewFront)
  end.

(* ------------------------------------------------------------------------ *)
(*  int find(PairHandle *item, const KEY& key) const;                       *)
(*  Returns: (status, item_opt)                                             *)
(*  status = e_success (0) or e_not_found (1)                               *)
(* ------------------------------------------------------------------------ *)

Definition bde_find (key : K) (sl : SkipList R K V) : itree (stmE R) (nat * option (Pair K V)) :=
  path <- find_path lt_k sl key ;;
  pred0 <- get_path path 0 ;;
  nextOpt <- read_next pred0 0 ;;
  match nextOpt with
  | None => Ret (e_not_found, None)
  | Some node =>
      if eq_k (get_key node) key then
        Ret (e_success, Some node)
      else
        Ret (e_not_found, None)
  end.

(* ------------------------------------------------------------------------ *)
(*  int front(PairHandle *front) const;                                     *)
(*  Returns: (status, front_opt)                                            *)
(* ------------------------------------------------------------------------ *)

Definition bde_front (sl : SkipList R K V) : itree (stmE R) (nat * option (Pair K V)) :=
  frontOpt <- read_next (sl_head sl) 0 ;;
  match frontOpt with
  | None => Ret (e_not_found, None)
  | Some node => Ret (e_success, Some node)
  end.

(* ------------------------------------------------------------------------ *)
(*  int back(PairHandle *back) const;                                       *)
(*  Returns: (status, back_opt)                                             *)
(* ------------------------------------------------------------------------ *)

Definition bde_back (sl : SkipList R K V) : itree (stmE R) (nat * option (Pair K V)) :=
  backOpt <- back sl ;;
  match backOpt with
  | None => Ret (e_not_found, None)
  | Some node => Ret (e_success, Some node)
  end.

(* ------------------------------------------------------------------------ *)
(*  int pop_front(PairHandle *item = 0);                                     *)
(*  Returns: (status, item_opt)                                             *)
(* ------------------------------------------------------------------------ *)

Definition bde_pop_front (sl : SkipList R K V) : itree (stmE R) (nat * option (Pair K V)) :=
  firstOpt <- read_next (sl_head sl) 0 ;;
  match firstOpt with
  | None => Ret (e_not_found, None)
  | Some node =>
      unlink_first_from_head (sl_head sl) node (get_level node) ;;
      Ret (e_success, Some node)
  end.

(* ------------------------------------------------------------------------ *)
(*  int remove(const Pair *reference);                                      *)
(*  Returns: status                                                         *)
(* ------------------------------------------------------------------------ *)

Definition bde_remove (pair : Pair K V) (sl : SkipList R K V) : itree (stmE R) nat :=
  result <- remove_pair lt_k eq_k pair sl ;;
  if result then Ret e_success else Ret e_not_found.

(* ------------------------------------------------------------------------ *)
(*  int remove_all();                                                        *)
(*  Returns: count of removed items                                         *)
(* ------------------------------------------------------------------------ *)

Definition bde_remove_all (sl : SkipList R K V) : itree (stmE R) nat :=
  remove_all sl.

(* ------------------------------------------------------------------------ *)
(*  bool exists(const KEY& key) const;                                      *)
(* ------------------------------------------------------------------------ *)

Definition bde_exists (key : K) (sl : SkipList R K V) : itree (stmE R) bool :=
  lvl <- STM.read_tvar (sl_level sl) ;;
  find_key_aux lt_k eq_k (sl_head sl) key lvl.

(* ------------------------------------------------------------------------ *)
(*  bool is_empty() const;                                                   *)
(* ------------------------------------------------------------------------ *)

Definition bde_is_empty (sl : SkipList R K V) : itree (stmE R) bool :=
  is_empty sl.

(* ------------------------------------------------------------------------ *)
(*  int length() const;                                                     *)
(* ------------------------------------------------------------------------ *)

Definition bde_length (sl : SkipList R K V) : itree (stmE R) nat :=
  length sl.

(* ------------------------------------------------------------------------ *)
(*  int next(PairHandle *next, const Pair *reference) const;                *)
(*  Returns: (status, next_opt)                                             *)
(* ------------------------------------------------------------------------ *)

Definition bde_next (pair : Pair K V) : itree (stmE R) (nat * option (Pair K V)) :=
  nextOpt <- next pair ;;
  match nextOpt with
  | None => Ret (e_not_found, None)
  | Some node => Ret (e_success, Some node)
  end.

(* ------------------------------------------------------------------------ *)
(*  int previous(PairHandle *prevPair, const Pair *reference) const;        *)
(*  Returns: (status, prev_opt)                                             *)
(* ------------------------------------------------------------------------ *)

Definition bde_previous (pair : Pair K V) (sl : SkipList R K V) : itree (stmE R) (nat * option (Pair K V)) :=
  prevOpt <- previous eq_k pair sl ;;
  match prevOpt with
  | None => Ret (e_not_found, None)
  | Some node => Ret (e_success, Some node)
  end.

(* ------------------------------------------------------------------------ *)
(*  int find_lower_bound(PairHandle *item, const KEY& key) const;             *)
(*  Returns: (status, item_opt)                                             *)
(* ------------------------------------------------------------------------ *)

Definition bde_find_lower_bound (key : K) (sl : SkipList R K V) : itree (stmE R) (nat * option (Pair K V)) :=
  result <- find_lower_bound lt_k key sl ;;
  match result with
  | None => Ret (e_not_found, None)
  | Some node => Ret (e_success, Some node)
  end.

(* ------------------------------------------------------------------------ *)
(*  int find_upper_bound(PairHandle *item, const KEY& key) const;             *)
(*  Returns: (status, item_opt)                                             *)
(* ------------------------------------------------------------------------ *)

Definition bde_find_upper_bound (key : K) (sl : SkipList R K V) : itree (stmE R) (nat * option (Pair K V)) :=
  result <- find_upper_bound lt_k eq_k key sl ;;
  match result with
  | None => Ret (e_not_found, None)
  | Some node => Ret (e_success, Some node)
  end.

End BDECompatible.

(* ========================================================================= *)
(*                            Construction                                   *)
(* ========================================================================= *)

Definition create {R : STM.TVars} {K V : Type} (dummyKey : K) (dummyVal : V) : itree (stmE R) (SkipList R K V) :=
  headNode <- new_node dummyKey dummyVal (max_levels - 1) ;;
  lvlTV <- STM.new_tvar 0 ;;
  lenTV <- STM.new_tvar 0 ;;
  Ret (mkSkipList headNode max_levels lvlTV lenTV).

Definition create_io {R : STM.TVars} {K V : Type} (dummyKey : K) (dummyVal : V) : itree (stmIO R) (SkipList R K V) :=
  STM.atomically (create dummyKey dummyVal).

End SkipList.

(* ========================================================================= *)
(*                              Test Module                                  *)
(* ========================================================================= *)

Module SkipListTest.
Import SkipList.

Definition nat_lt (x y : nat) : bool := Nat.ltb x y.
Definition nat_eq (x y : nat) : bool := Nat.eqb x y.

(* STM test functions *)
Definition stm_test_insert_lookup {R : STM.TVars} : itree (stmE R) bool :=
  sl <- create 0 0 ;;
  (* Use multiple levels to test skip list structure *)
  insert nat_lt nat_eq 5 50 sl 2 ;;
  insert nat_lt nat_eq 3 30 sl 1  ;;
  insert nat_lt nat_eq 7 70 sl 0 ;;
  insert nat_lt nat_eq 1 10 sl 1  ;;

  v5 <- lookup nat_lt nat_eq 5 sl ;;
  v3 <- lookup nat_lt nat_eq 3 sl ;;
  v7 <- lookup nat_lt nat_eq 7 sl ;;
  v1 <- lookup nat_lt nat_eq 1  sl ;;
  v9 <- lookup nat_lt nat_eq 9 sl ;;

  let c1 := match v5 with Some n => Nat.eqb n 50 | _ => false end in
  let c2 := match v3 with Some n => Nat.eqb n 30 | _ => false end in
  let c3 := match v7 with Some n => Nat.eqb n 70 | _ => false end in
  let c4 := match v1 with Some n => Nat.eqb n 10 | _ => false end in
  let c5 := match v9 with None => true | _ => false end in

  Ret (andb c1 (andb c2 (andb c3 (andb c4 c5)))).

Definition stm_test_delete {R : STM.TVars} : itree (stmE R) bool :=
  sl <- create 0 0 ;;
  (* Use multiple levels for delete test too *)
  insert nat_lt nat_eq 5 50 sl 2 ;;
  insert nat_lt nat_eq 3 30 sl 1 ;;
  insert nat_lt nat_eq 7 70 sl 0 ;;

  (* Delete node at level 2 *)
  remove nat_lt nat_eq 5 sl ;;

  v5 <- lookup nat_lt nat_eq 5 sl ;;
  v3 <- lookup nat_lt nat_eq 3 sl ;;
  v7 <- lookup nat_lt nat_eq 7 sl ;;

  let c1 := match v5 with None => true | _ => false end in
  let c2 := match v3 with Some n => Nat.eqb n 30 | _ => false end in
  let c3 := match v7 with Some n => Nat.eqb n 70 | _ => false end in

  Ret (andb c1 (andb c2 c3)).

Definition fivehundred : nat := 500.
#[global] Instance fivehundred_mapping : OperationMapping (Ref (@fivehundred)) :=
  pure_cpp [] []
    (Structured (Verbatim "500u")).

Definition stm_test_update {R : STM.TVars} : itree (stmE R) bool :=
  sl <- create 0 0 ;;
  insert nat_lt nat_eq 5 50 sl 0 ;;
  insert nat_lt nat_eq 5 fivehundred  sl 0 ;;

  v <- lookup nat_lt nat_eq 5 sl ;;
  Ret (match v with Some n => Nat.eqb n fivehundred | _ => false end).

Definition stm_test_minimum {R : STM.TVars} : itree (stmE R) bool :=
  sl <- create 0 0 ;;
  insert nat_lt nat_eq 5 50 sl 0 ;;
  insert nat_lt nat_eq 3 30 sl 0 ;;
  insert nat_lt nat_eq 7 70 sl 0 ;;

  minOpt <- minimum sl ;;
  Ret (match minOpt with
       | Some (k, v) => andb (Nat.eqb k 3) (Nat.eqb v 30)
       | _ => false
       end).

(* BDE-compatible operation tests *)

Definition stm_test_length_is_empty {R : STM.TVars} : itree (stmE R) bool :=
  sl <- create 0 0 ;;
  empty1 <- is_empty sl ;;
  len1 <- length sl ;;
  insert nat_lt nat_eq 5 50 sl 0 ;;
  insert nat_lt nat_eq 3 30 sl 0 ;;
  empty2 <- is_empty sl ;;
  len2 <- length sl ;;
  let c1 := empty1 in
  let c2 := Nat.eqb len1 0 in
  let c3 := negb empty2 in
  let c4 := Nat.eqb len2 2 in
  Ret (andb c1 (andb c2 (andb c3 c4))).

Definition stm_test_front_back {R : STM.TVars} : itree (stmE R) bool :=
  sl <- create 0 0 ;;
  insert nat_lt nat_eq 5 50 sl 0 ;;
  insert nat_lt nat_eq 3 30 sl 0 ;;
  insert nat_lt nat_eq 7 70 sl 0 ;;
  frontOpt <- front sl ;;
  backOpt <- back sl ;;
  let c1 := match frontOpt with
            | Some p => Nat.eqb (key p) 3
            | None => false
            end in
  let c2 := match backOpt with
            | Some p => Nat.eqb (key p) 7
            | None => false
            end in
  Ret (andb c1 c2).

Definition stm_test_pop_front {R : STM.TVars} : itree (stmE R) bool :=
  sl <- create 0 0 ;;
  insert nat_lt nat_eq 5 50 sl 0 ;;
  insert nat_lt nat_eq 3 30 sl 0 ;;
  insert nat_lt nat_eq 7 70 sl 0 ;;
  pop1 <- pop_front sl ;;
  pop2 <- pop_front sl ;;
  len <- length sl ;;
  let c1 := match pop1 with Some (k, v) => andb (Nat.eqb k 3) (Nat.eqb v 30) | _ => false end in
  let c2 := match pop2 with Some (k, v) => andb (Nat.eqb k 5) (Nat.eqb v 50) | _ => false end in
  let c3 := Nat.eqb len 1  in
  Ret (andb c1 (andb c2 c3)).

Definition stm_test_add_unique {R : STM.TVars} : itree (stmE R) bool :=
  sl <- create 0 0 ;;
  r1 <- add_unique nat_lt nat_eq 5 50 sl 0 ;;
  r2 <- add_unique nat_lt nat_eq 5 fivehundred  sl 0 ;;  (* Should fail - key exists *)
  r3 <- add_unique nat_lt nat_eq 3 30 sl 0 ;;
  v5 <- lookup nat_lt nat_eq 5 sl ;;
  len <- length sl ;;
  let c1 := r1 in
  let c2 := negb r2 in
  let c3 := r3 in
  let c4 := match v5 with Some n => Nat.eqb n 50 | _ => false end in (* Value unchanged *)
  let c5 := Nat.eqb len 2 in
  Ret (andb c1 (andb c2 (andb c3 (andb c4 c5)))).

Definition stm_test_find {R : STM.TVars} : itree (stmE R) bool :=
  sl <- create 0 0 ;;
  insert nat_lt nat_eq 5 50 sl 0 ;;
  insert nat_lt nat_eq 3 30 sl 0 ;;
  pairOpt <- find nat_lt nat_eq 5 sl ;;
  noneOpt <- find nat_lt nat_eq 9 sl ;;
  let c1 := match pairOpt with
            | Some p =>
                let k := key p in
                Nat.eqb k 5
            | None => false
            end in
  let c2 := match noneOpt with None => true | _ => false end in
  Ret (andb c1 c2).

Definition stm_test_navigation {R : STM.TVars} : itree (stmE R) bool :=
  sl <- create 0 0 ;;
  insert nat_lt nat_eq 1 10 sl 0 ;;
  insert nat_lt nat_eq 3 30 sl 0 ;;
  insert nat_lt nat_eq 5 50 sl 0 ;;
  frontOpt <- front sl ;;
  match frontOpt with
  | None => Ret false
  | Some first =>
      nextOpt <- next first ;;
      match nextOpt with
      | None => Ret false
      | Some second =>
          prevOpt <- previous nat_eq second sl ;;
          let c1 := Nat.eqb (key first) 1 in
          let c2 := Nat.eqb (key second) 3 in
          let c3 := match prevOpt with
                    | Some p => Nat.eqb (key p) 1
                    | None => false
                    end in
          Ret (andb c1 (andb c2 c3))
      end
  end.

Definition stm_test_bounds {R : STM.TVars} : itree (stmE R) bool :=
  sl <- create 0 0 ;;
  insert nat_lt nat_eq 2 20 sl 0 ;;
  insert nat_lt nat_eq 4 40 sl 0 ;;
  insert nat_lt nat_eq 6 60 sl 0 ;;
  (* find_lower_bound 3 should return 4 (first >= 3) *)
  lb3 <- find_lower_bound nat_lt 3 sl ;;
  (* find_lower_bound 4 should return 4 (first >= 4) *)
  lb4 <- find_lower_bound nat_lt 4 sl ;;
  (* find_upper_bound 4 should return 6 (first > 4) *)
  ub4 <- find_upper_bound nat_lt nat_eq 4 sl ;;
  let c1 := match lb3 with Some p => Nat.eqb (key p) 4 | None => false end in
  let c2 := match lb4 with Some p => Nat.eqb (key p) 4 | None => false end in
  let c3 := match ub4 with Some p => Nat.eqb (key p) 6 | None => false end in
  Ret (andb c1 (andb c2 c3)).

Definition stm_test_remove_all {R : STM.TVars} : itree (stmE R) bool :=
  sl <- create 0 0 ;;
  insert nat_lt nat_eq 5 50 sl 0 ;;
  insert nat_lt nat_eq 3 30 sl 0 ;;
  insert nat_lt nat_eq 7 70 sl 0 ;;
  count <- remove_all sl ;;
  empty <- is_empty sl ;;
  len <- length sl ;;
  let c1 := Nat.eqb count 3 in
  let c2 := empty in
  let c3 := Nat.eqb len 0 in
  Ret (andb c1 (andb c2 c3)).

(* BDE-compatible API test *)
Definition stm_test_bde_api {R : STM.TVars} : itree (stmE R) bool :=
  sl <- create 0 0 ;;

  (* Test bde_add with newFrontFlag *)
  result1 <- bde_add nat_lt nat_eq 5 50 sl 0 ;;
  let '(pair1, front1) := result1 in

  result2 <- bde_add nat_lt nat_eq 3 30 sl 0 ;;
  let '(pair2, front2) := result2 in

  result3 <- bde_add nat_lt nat_eq 7 70 sl 0 ;;
  let '(pair3, front3) := result3 in

  (* First insert should be front, second should also be front (3 < 5), third not *)
  let c1 := front1 in
  let c2 := front2 in
  let c3 := negb front3 in

  (* Test bde_find with status codes *)
  findResult <- bde_find nat_lt nat_eq 5 sl ;;
  let '(status1, item1) := findResult in
  let c4 := Nat.eqb status1 e_success in

  findResult2 <- bde_find nat_lt nat_eq 9 sl ;;
  let '(status2, item2) := findResult2 in
  let c5 := Nat.eqb status2 e_not_found in

  (* Test bde_add_unique with duplicate detection *)
  uniqueResult <- bde_add_unique nat_lt nat_eq 5 fivehundred sl 0 ;;
  let '(status3, _, _) := uniqueResult in
  let c6 := Nat.eqb status3 e_duplicate in

  (* Test bde_front/bde_back - these don't use lt_k/eq_k *)
  frontResult <- bde_front sl ;;
  let '(status4, frontItem) := frontResult in
  let c7 := Nat.eqb status4 e_success in
  let c8 := match frontItem with
            | Some p => Nat.eqb (key p) 3
            | None => false
            end in

  backResult <- bde_back sl ;;
  let '(status5, backItem) := backResult in
  let c9 := Nat.eqb status5 e_success in
  let c10 := match backItem with
             | Some p => Nat.eqb (key p) 7
             | None => false
             end in

  Ret (andb c1 (andb c2 (andb c3 (andb c4 (andb c5 (andb c6 (andb c7 (andb c8 (andb c9 c10))))))))).

(* IO wrappers *)
Definition test_insert_lookup {R : STM.TVars} : itree (stmIO R) bool :=
  STM.atomically stm_test_insert_lookup.

Definition test_delete {R : STM.TVars} : itree (stmIO R) bool :=
  STM.atomically stm_test_delete.

Definition test_update {R : STM.TVars} : itree (stmIO R) bool :=
  STM.atomically stm_test_update.

Definition test_minimum {R : STM.TVars} : itree (stmIO R) bool :=
  STM.atomically stm_test_minimum.

Definition test_length_is_empty {R : STM.TVars} : itree (stmIO R) bool :=
  STM.atomically stm_test_length_is_empty.

Definition test_front_back {R : STM.TVars} : itree (stmIO R) bool :=
  STM.atomically stm_test_front_back.

Definition test_pop_front {R : STM.TVars} : itree (stmIO R) bool :=
  STM.atomically stm_test_pop_front.

Definition test_add_unique {R : STM.TVars} : itree (stmIO R) bool :=
  STM.atomically stm_test_add_unique.

Definition test_find {R : STM.TVars} : itree (stmIO R) bool :=
  STM.atomically stm_test_find.

Definition test_navigation {R : STM.TVars} : itree (stmIO R) bool :=
  STM.atomically stm_test_navigation.

Definition test_bounds {R : STM.TVars} : itree (stmIO R) bool :=
  STM.atomically stm_test_bounds.

Definition test_remove_all {R : STM.TVars} : itree (stmIO R) bool :=
  STM.atomically stm_test_remove_all.

Definition test_bde_api {R : STM.TVars} : itree (stmIO R) bool :=
  STM.atomically stm_test_bde_api.

Definition run_tests {R : STM.TVars} : itree (stmIO R) nat :=
  r1 <- test_insert_lookup ;;
  r2 <- test_delete ;;
  r3 <- test_update ;;
  r4 <- test_minimum ;;
  r5 <- test_length_is_empty ;;
  r6 <- test_front_back ;;
  r7 <- test_pop_front ;;
  r8 <- test_add_unique ;;
  r9 <- test_find ;;
  r10 <- test_navigation ;;
  r11 <- test_bounds ;;
  r12 <- test_remove_all ;;
  r13 <- test_bde_api ;;
  let passed := (if r1 then 1 else 0) +
                (if r2 then 1 else 0) +
                (if r3 then 1 else 0) +
                (if r4 then 1 else 0) +
                (if r5 then 1 else 0) +
                (if r6 then 1 else 0) +
                (if r7 then 1 else 0) +
                (if r8 then 1 else 0) +
                (if r9 then 1 else 0) +
                (if r10 then 1 else 0) +
                (if r11 then 1 else 0) +
                (if r12 then 1 else 0) +
                (if r13 then 1 else 0) in
  Ret passed.

End SkipListTest.

(* ========================================================================= *)
(*                         Verification Module                               *)
(* ========================================================================= *)

(* This module defines a pure functional dictionary model (sorted association
   list), proves standard dictionary laws for it, and states refinement
   theorems connecting the STM skip list operations to the pure model.

   The dictionary laws are fully proved.  The refinement theorems are
   stated but admitted, because the skip list operates in an axiomatized
   STM monad with no equational theory.

   The module is marked with Crane Extract Skip Module so it produces no
   C++ output. *)

Module Verification.

Import SkipList.

(* ======================================================================= *)
(*  Section 1: Comparison Function Properties                              *)
(* ======================================================================= *)

(* --- General strict-order class ---------------------------------------- *)

Class StrictOrder {A : Type} (ltA eqA : A -> A -> bool) : Prop := {
  so_irrefl   : forall x, ltA x x = false;
  so_trans    : forall x y z, ltA x y = true -> ltA y z = true -> ltA x z = true;
  so_asym     : forall x y, ltA x y = true -> ltA y x = false;
  so_eq_refl  : forall x, eqA x x = true;
  so_eq_sym   : forall x y, eqA x y = eqA y x;
  so_eq_true  : forall x y, eqA x y = true <-> x = y;
  so_trichotomy : forall x y,
    ltA x y = true \/ eqA x y = true \/ ltA y x = true
}.

(* --- nat_lt / nat_eq form a strict order ------------------------------- *)

Definition nat_lt := SkipListTest.nat_lt.
Definition nat_eq := SkipListTest.nat_eq.

Lemma nat_lt_irrefl : forall n, nat_lt n n = false.
Proof. intros n. unfold nat_lt, SkipListTest.nat_lt. apply Nat.ltb_irrefl. Qed.

Lemma nat_lt_trans : forall x y z,
  nat_lt x y = true -> nat_lt y z = true -> nat_lt x z = true.
Proof.
  intros x y z Hxy Hyz.
  unfold nat_lt, SkipListTest.nat_lt in *.
  apply Nat.ltb_lt in Hxy. apply Nat.ltb_lt in Hyz.
  apply Nat.ltb_lt. lia.
Qed.

Lemma nat_lt_asym : forall x y, nat_lt x y = true -> nat_lt y x = false.
Proof.
  intros x y Hxy. unfold nat_lt, SkipListTest.nat_lt in *.
  apply Nat.ltb_lt in Hxy.
  apply Nat.ltb_ge. lia.
Qed.

Lemma nat_eq_refl : forall n, nat_eq n n = true.
Proof. intros n. unfold nat_eq, SkipListTest.nat_eq. apply Nat.eqb_refl. Qed.

Lemma nat_eq_sym : forall x y, nat_eq x y = nat_eq y x.
Proof.
  intros x y. unfold nat_eq, SkipListTest.nat_eq.
  destruct (Nat.eqb_spec x y); destruct (Nat.eqb_spec y x); subst; auto; lia.
Qed.

Lemma nat_eq_true_iff : forall x y, nat_eq x y = true <-> x = y.
Proof.
  intros x y. unfold nat_eq, SkipListTest.nat_eq. split.
  - apply Nat.eqb_eq.
  - intros; subst; apply Nat.eqb_refl.
Qed.

Lemma nat_trichotomy : forall x y,
  nat_lt x y = true \/ nat_eq x y = true \/ nat_lt y x = true.
Proof.
  intros x y. unfold nat_lt, nat_eq, SkipListTest.nat_lt, SkipListTest.nat_eq.
  destruct (Nat.lt_trichotomy x y) as [H | [H | H]].
  - left. apply Nat.ltb_lt. exact H.
  - right; left. subst. apply Nat.eqb_refl.
  - right; right. apply Nat.ltb_lt. exact H.
Qed.

Global Instance nat_StrictOrder : StrictOrder nat_lt nat_eq := {
  so_irrefl     := nat_lt_irrefl;
  so_trans      := nat_lt_trans;
  so_asym       := nat_lt_asym;
  so_eq_refl    := nat_eq_refl;
  so_eq_sym     := nat_eq_sym;
  so_eq_true    := nat_eq_true_iff;
  so_trichotomy := nat_trichotomy
}.

(* ======================================================================= *)
(*  Section 2: Pure Dictionary Model                                       *)
(* ======================================================================= *)

(* A dictionary is a sorted association list (sorted by key). *)
Definition dict (K V : Type) := list (K * V).

Section DictOps.

Variable K V : Type.
Variable lt_k : K -> K -> bool.
Variable eq_k : K -> K -> bool.

(* Lookup by key *)
Fixpoint dict_lookup (k : K) (d : dict K V) : option V :=
  match d with
  | nil => None
  | (k', v') :: rest =>
      if eq_k k k' then Some v'
      else dict_lookup k rest
  end.

(* Insert into sorted position (replaces if key exists) *)
Fixpoint dict_insert (k : K) (v : V) (d : dict K V) : dict K V :=
  match d with
  | nil => (k, v) :: nil
  | (k', v') :: rest =>
      if eq_k k k' then (k, v) :: rest        (* replace *)
      else if lt_k k k' then (k, v) :: (k', v') :: rest  (* insert before *)
      else (k', v') :: dict_insert k v rest   (* keep going *)
  end.

(* Remove by key *)
Fixpoint dict_remove (k : K) (d : dict K V) : dict K V :=
  match d with
  | nil => nil
  | (k', v') :: rest =>
      if eq_k k k' then rest
      else (k', v') :: dict_remove k rest
  end.

(* Membership test *)
Fixpoint dict_member (k : K) (d : dict K V) : bool :=
  match d with
  | nil => false
  | (k', _) :: rest =>
      if eq_k k k' then true
      else dict_member k rest
  end.

(* Minimum element (head of sorted list) *)
Definition dict_minimum (d : dict K V) : option (K * V) :=
  match d with
  | nil => None
  | x :: _ => Some x
  end.

(* Length *)
Definition dict_length (d : dict K V) : nat := List.length d.

(* Is empty *)
Definition dict_is_empty (d : dict K V) : bool :=
  match d with
  | nil => true
  | _ => false
  end.

(* Front element (same as minimum for sorted list) *)
Definition dict_front (d : dict K V) : option (K * V) := dict_minimum d.

(* Back element (last element) *)
Fixpoint dict_back (d : dict K V) : option (K * V) :=
  match d with
  | nil => None
  | x :: nil => Some x
  | _ :: rest => dict_back rest
  end.

(* Pop front: return head and tail *)
Definition dict_pop_front (d : dict K V) : option (K * V) * dict K V :=
  match d with
  | nil => (None, nil)
  | x :: rest => (Some x, rest)
  end.

(* Sorted predicate: keys are in strictly increasing order *)
Inductive dict_sorted : dict K V -> Prop :=
  | sorted_nil : dict_sorted nil
  | sorted_one : forall k v, dict_sorted ((k, v) :: nil)
  | sorted_cons : forall k1 v1 k2 v2 rest,
      lt_k k1 k2 = true ->
      dict_sorted ((k2, v2) :: rest) ->
      dict_sorted ((k1, v1) :: (k2, v2) :: rest).

End DictOps.

Arguments dict_lookup {K V} _ _ _.
Arguments dict_insert {K V} _ _ _ _ _.
Arguments dict_remove {K V} _ _ _.
Arguments dict_member {K V} _ _ _.
Arguments dict_minimum {K V} _.
Arguments dict_length {K V} _.
Arguments dict_is_empty {K V} _.
Arguments dict_front {K V} _.
Arguments dict_back {K V} _.
Arguments dict_pop_front {K V} _.
Arguments dict_sorted {K V} _ _.

(* ======================================================================= *)
(*  Section 3: Dictionary Laws                                             *)
(* ======================================================================= *)

Section DictLaws.

Variable K V : Type.
Variable lt_k eq_k : K -> K -> bool.
Variable SO : @StrictOrder K lt_k eq_k.
#[local] Existing Instance SO.

(* -- Insert / Lookup (same key) ---------------------------------------- *)

Lemma dict_insert_lookup_same : forall k v (d : dict K V),
  dict_lookup eq_k k (dict_insert lt_k eq_k k v d) = Some v.
Proof.
  intros k v d. induction d as [| [k' v'] rest IH].
  - simpl. rewrite so_eq_refl. reflexivity.
  - simpl.
    destruct (eq_k k k') eqn:Heq.
    + simpl. rewrite so_eq_refl. reflexivity.
    + destruct (lt_k k k') eqn:Hlt.
      * simpl. rewrite so_eq_refl. reflexivity.
      * simpl. rewrite Heq. exact IH.
Qed.

(* -- Insert / Lookup (different key) ----------------------------------- *)

Lemma dict_insert_lookup_other : forall k1 k2 v (d : dict K V),
  k1 <> k2 ->
  dict_lookup eq_k k1 (dict_insert lt_k eq_k k2 v d) = dict_lookup eq_k k1 d.
Proof.
  intros k1 k2 v d Hneq. induction d as [| [k' v'] rest IH].
  - simpl.
    destruct (eq_k k1 k2) eqn:Heq.
    + apply so_eq_true in Heq. contradiction.
    + reflexivity.
  - simpl.
    destruct (eq_k k2 k') eqn:Heq2k'.
    + (* k2 = k' — replacing entry *)
      simpl.
      destruct (eq_k k1 k2) eqn:Heq1k2.
      * apply so_eq_true in Heq1k2. contradiction.
      * destruct (eq_k k1 k') eqn:Heq1k'.
        -- apply so_eq_true in Heq2k'. apply so_eq_true in Heq1k'. subst. contradiction.
        -- reflexivity.
    + destruct (lt_k k2 k') eqn:Hlt.
      * (* k2 < k' — inserting before *)
        simpl.
        destruct (eq_k k1 k2) eqn:Heq1k2.
        -- apply so_eq_true in Heq1k2. contradiction.
        -- reflexivity.
      * (* k2 > k' — keep going *)
        simpl.
        destruct (eq_k k1 k') eqn:Heq1k'.
        -- reflexivity.
        -- exact IH.
Qed.

(* -- Remove / Lookup (same key) ---------------------------------------- *)

(* Helper: in a sorted list, the head key cannot appear in the tail *)
Lemma sorted_head_not_in_tail : forall k v (rest : dict K V),
  dict_sorted lt_k ((k, v) :: rest) ->
  dict_lookup eq_k k rest = None.
Proof.
  intros k v rest. revert k v.
  induction rest as [| [k2 v2] rest2 IH2]; intros k v Hsorted.
  - reflexivity.
  - simpl.
    inversion Hsorted as [| | ? ? ? ? ? Hlt_kk2 Hsrest]; subst.
    destruct (eq_k k k2) eqn:Heq2.
    + apply so_eq_true in Heq2. subst k2.
      rewrite so_irrefl in Hlt_kk2. discriminate.
    + apply (IH2 k v).
      inversion Hsrest as [| ? ? | ? ? ? ? ? Hlt_k2k3 Hsrest2]; subst.
      * constructor.
      * constructor.
        -- exact (so_trans _ _ _ Hlt_kk2 Hlt_k2k3).
        -- exact Hsrest2.
Qed.

Lemma dict_remove_lookup_same : forall k (d : dict K V),
  dict_sorted lt_k d ->
  dict_lookup eq_k k (dict_remove eq_k k d) = None.
Proof.
  intros k d Hsorted. induction d as [| [k' v'] rest IH].
  - reflexivity.
  - simpl.
    destruct (eq_k k k') eqn:Heq.
    + (* k = k' — removed this entry *)
      apply so_eq_true in Heq. subst k'.
      eapply sorted_head_not_in_tail. exact Hsorted.
    + simpl. rewrite Heq.
      inversion Hsorted as [| ? ? | ? ? ? ? ? Hlt_k'k2 Hsrest]; subst.
      * apply IH. constructor.
      * exact (IH Hsrest).
Qed.

(* -- Remove / Lookup (different key) ----------------------------------- *)

Lemma dict_remove_lookup_other : forall k1 k2 (d : dict K V),
  k1 <> k2 ->
  dict_lookup eq_k k1 (dict_remove eq_k k2 d) = dict_lookup eq_k k1 d.
Proof.
  intros k1 k2 d Hneq. induction d as [| [k' v'] rest IH].
  - reflexivity.
  - simpl.
    destruct (eq_k k2 k') eqn:Heq2k'.
    + (* k2 = k' — this entry is removed *)
      apply so_eq_true in Heq2k'. subst k'.
      destruct (eq_k k1 k2) eqn:Heq1k2.
      * apply so_eq_true in Heq1k2. contradiction.
      * reflexivity.
    + (* k2 <> k' — entry kept *)
      simpl.
      destruct (eq_k k1 k') eqn:Heq1k'.
      * reflexivity.
      * exact IH.
Qed.

(* -- Insert preserves sorted ------------------------------------------- *)

Lemma dict_insert_sorted : forall k v (d : dict K V),
  dict_sorted lt_k d ->
  dict_sorted lt_k (dict_insert lt_k eq_k k v d).
Proof.
  intros k v d Hsorted.
  induction d as [| [k' v'] rest IH].
  - simpl. constructor.
  - simpl.
    destruct (eq_k k k') eqn:Heq.
    + (* k = k': replace in place *)
      apply so_eq_true in Heq. subst k'.
      inversion Hsorted as [| ? ? | ? ? ? ? ? Hlt_k2 Hsrest]; subst.
      * constructor.
      * constructor; assumption.
    + destruct (lt_k k k') eqn:Hlt.
      * (* k < k': insert before *)
        constructor; [exact Hlt | exact Hsorted].
      * (* k > k': recurse into rest, keep k' at head *)
        assert (Hlt_k'_k : lt_k k' k = true). {
          destruct (so_trichotomy k' k) as [Ht | [Ht | Ht]].
          - exact Ht.
          - apply so_eq_true in Ht. subst.
            rewrite so_eq_refl in Heq. discriminate.
          - rewrite Ht in Hlt. discriminate.
        }
        inversion Hsorted as [| ? ? | ? ? ? ? ? Hlt_k'k2 Hsrest]; subst.
        -- (* rest = nil *)
           simpl. constructor; [exact Hlt_k'_k | constructor].
        -- (* rest = (k2, v2) :: rest' *)
           specialize (IH Hsrest).
           (* Simplify dict_insert in both goal and IH *)
           change (dict_insert lt_k eq_k k v ((k2, v2) :: rest0))
             with (if eq_k k k2 then (k, v) :: rest0
                   else if lt_k k k2 then (k, v) :: (k2, v2) :: rest0
                   else (k2, v2) :: dict_insert lt_k eq_k k v rest0) in *.
           destruct (eq_k k k2) eqn:Heq2.
           ++ (* k = k2 *)
              apply so_eq_true in Heq2. subst.
              constructor; [exact Hlt_k'k2 | exact IH].
           ++ destruct (lt_k k k2) eqn:Hlt2.
              ** (* k < k2: head is (k, v) *)
                 constructor; [exact Hlt_k'_k | exact IH].
              ** (* k > k2: head is (k2, v2) *)
                 constructor; [exact Hlt_k'k2 | exact IH].
Qed.

(* -- Remove preserves sorted ------------------------------------------- *)

Lemma dict_remove_sorted : forall k (d : dict K V),
  dict_sorted lt_k d ->
  dict_sorted lt_k (dict_remove eq_k k d).
Proof.
  intros k d Hsorted. induction d as [| [k' v'] rest IH].
  - constructor.
  - simpl.
    destruct (eq_k k k') eqn:Heq.
    + (* k = k': remove this entry, rest is sorted *)
      inversion Hsorted as [| ? ? | ? ? ? ? ? Hlt_k'k2 Hsrest]; subst.
      * constructor.
      * exact Hsrest.
    + (* k <> k': keep this entry *)
      inversion Hsorted as [| ? ? | ? ? ? ? ? Hlt_k'k2 Hsrest]; subst.
      * simpl. constructor.
      * specialize (IH Hsrest).
        change (dict_remove eq_k k ((k2, v2) :: rest0))
          with (if eq_k k k2 then rest0 else (k2, v2) :: dict_remove eq_k k rest0) in *.
        destruct (eq_k k k2) eqn:Heq2.
        -- (* removing k2 from rest *)
           inversion Hsrest as [| ? ? | ? ? ? ? ? Hlt_k2k3 Hsrest2]; subst.
           ++ constructor.
           ++ constructor.
              ** exact (so_trans _ _ _ Hlt_k'k2 Hlt_k2k3).
              ** exact Hsrest2.
        -- constructor; [exact Hlt_k'k2 | exact IH].
Qed.

(* -- Member iff Lookup ------------------------------------------------- *)

Lemma dict_member_iff_lookup : forall k (d : dict K V),
  dict_member eq_k k d = true <-> exists v, dict_lookup eq_k k d = Some v.
Proof.
  intros k d. induction d as [| [k' v'] rest IH].
  - simpl. split.
    + discriminate.
    + intros [v Hv]. discriminate.
  - simpl. destruct (eq_k k k') eqn:Heq.
    + split.
      * intros _. exists v'. reflexivity.
      * intros _. reflexivity.
    + exact IH.
Qed.

(* -- Minimum is head --------------------------------------------------- *)

Lemma dict_minimum_is_head : forall (d : dict K V),
  dict_minimum d = match d with nil => None | x :: _ => Some x end.
Proof. destruct d; reflexivity. Qed.

(* -- Length after insert (new key) ------------------------------------- *)

Lemma dict_length_insert_new : forall k v (d : dict K V),
  dict_sorted lt_k d ->
  dict_member eq_k k d = false ->
  dict_length (dict_insert lt_k eq_k k v d) = S (dict_length d).
Proof.
  intros k v d Hsorted Hmem. induction d as [| [k' v'] rest IH].
  - reflexivity.
  - simpl in Hmem. destruct (eq_k k k') eqn:Heq.
    + discriminate.
    + simpl.
      destruct (eq_k k k') eqn:Heq2; [rewrite Heq in Heq2; discriminate |].
      destruct (lt_k k k') eqn:Hlt.
      * simpl. reflexivity.
      * simpl. f_equal.
        inversion Hsorted as [| ? ? | ? ? ? ? ? Hlt_k'k2 Hsrest]; subst.
        -- apply IH; [constructor | exact Hmem].
        -- apply IH; [exact Hsrest | exact Hmem].
Qed.

(* -- Length after remove (existing key) -------------------------------- *)

Lemma dict_length_remove_existing : forall k (d : dict K V),
  dict_sorted lt_k d ->
  dict_member eq_k k d = true ->
  dict_length (dict_remove eq_k k d) = pred (dict_length d).
Proof.
  intros k d Hsorted Hmem. induction d as [| [k' v'] rest IH].
  - simpl in Hmem. discriminate.
  - simpl dict_remove.
    destruct (eq_k k k') eqn:Heq.
    + reflexivity.
    + simpl in Hmem. rewrite Heq in Hmem.
      (* Goal: dict_length ((k', v') :: dict_remove eq_k k rest)
              = pred (dict_length ((k', v') :: rest))
         which is: S (dict_length (dict_remove eq_k k rest))
                 = dict_length rest *)
      destruct rest as [| [k2 v2] rest0].
      * simpl in Hmem. discriminate.
      * inversion Hsorted as [| ? ? | ? ? ? ? ? Hlt_k'k2 Hsrest]; subst.
        specialize (IH Hsrest Hmem).
        (* IH: dict_length (dict_remove eq_k k ((k2, v2) :: rest0))
              = pred (dict_length ((k2, v2) :: rest0)) *)
        unfold dict_length in *.
        simpl (Datatypes.length ((k', v') :: _)).
        simpl (Datatypes.length ((k2, v2) :: rest0)) in IH.
        simpl (Init.Nat.pred (S _)) in IH.
        simpl (Init.Nat.pred (S _)).
        f_equal. exact IH.
Qed.

End DictLaws.

(* ======================================================================= *)
(*  Section 4: Refinement Specification (Admitted)                         *)
(* ======================================================================= *)

(* These theorems state the intended relationship between the STM skip
   list and the pure dictionary model.  They cannot be proved because
   the skip list operates over axiomatized types (NodeRef, Path) in an
   STM monad with no equational theory, but they document the intended
   correctness contract.

   We axiomatize an abstract "contents" function that maps a live
   SkipList to its dictionary representation, then state each
   operation's correctness in terms of that abstraction. *)

Section Refinement.
Context {R : STM.TVars}.

Variable K V : Type.
Variable lt_k eq_k : K -> K -> bool.
Variable SO : @StrictOrder K lt_k eq_k.
#[local] Existing Instance SO.

(* Abstract contents function: snapshot of the skip list's logical state *)
Axiom sl_contents : SkipList R K V -> dict K V.

(* The contents are always sorted *)
Theorem sl_contents_sorted : forall sl,
  dict_sorted lt_k (sl_contents sl).
Proof. Admitted.

(* lookup returns dict_lookup of contents *)
Theorem lookup_correct : forall k sl result,
  (* If lookup k sl returns result in STM, then: *)
  result = dict_lookup eq_k k (sl_contents sl).
Proof. Admitted.

(* After insert, contents equal dict_insert of old contents.
   (Stated as: for any prior snapshot d, if sl_contents sl = d before
    the insert, then sl_contents sl = dict_insert ... after.) *)
Theorem insert_correct : forall (k : K) (v : V) (sl : SkipList R K V) (newLevel : nat) (d : dict K V),
  sl_contents sl = d ->
  (* After: insert lt_k eq_k k v sl newLevel ;; ... *)
  (* sl_contents sl = dict_insert lt_k eq_k k v d *)
  True. (* Placeholder — the real statement requires STM Hoare logic *)
Proof. Admitted.

(* After remove, contents equal dict_remove of old contents *)
Theorem remove_correct : forall (k : K) (sl : SkipList R K V) (d : dict K V),
  sl_contents sl = d ->
  (* After: remove lt_k eq_k k sl ;; ... *)
  (* sl_contents sl = dict_remove eq_k k d *)
  True.
Proof. Admitted.

(* member returns dict_member of contents *)
Theorem member_correct : forall k sl result,
  result = dict_member eq_k k (sl_contents sl).
Proof. Admitted.

(* minimum returns dict_minimum of contents *)
Theorem minimum_correct : forall sl result,
  result = dict_minimum (sl_contents sl).
Proof. Admitted.

(* length returns dict_length of contents *)
Theorem length_correct : forall sl result,
  result = dict_length (sl_contents sl).
Proof. Admitted.

(* pop_front returns dict_pop_front of contents *)
Theorem pop_front_correct : forall sl result_kv rest,
  (result_kv, rest) = dict_pop_front (sl_contents sl).
Proof. Admitted.

End Refinement.

End Verification.

Crane Extract Skip Module Verification.

(* Extract SkipList module - contains the TSkipList record and implementation *)
Set Crane BDE Directory "~/bde_install/".
Set Crane Loopify.
Crane Extraction "skiplist_bde" SkipList.
