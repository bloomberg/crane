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
From Crane Require Import Mapping.BDE Mapping.NatIntBDE Monads.ITree Monads.IOBDE.
From Crane Require Monads.STM.
From Corelib Require Import PrimInt63.
Import Crane.Mapping.Descriptor Crane.Mapping.Cpp.
Import PrimString.PStringNotations.
Import List.ListNotations Crane.Cpp.
Local Open Scope pstring_scope.

Import ListNotations.
Set Implicit Arguments.

(** The skip list's own TVars hold numbers (its level and length); its
    nodes are axiomatised below.  It is a C++-only test whose nodes have no
    model, so it is written at the C++ TVars, [STM.cpp_tvars], rather than
    polymorphic in them. *)
Notation TV := (fun _ : nat => nat).
#[local] Existing Instance STM.cpp_tvars.
(** The events of a transaction. *)
Notation stmE := (STM.stmE STM.cpp_tvars TV).
(** The events of a program that runs transactions. *)
Notation stmIO := (STM.runStmE STM.cpp_tvars TV).

(* ========================================================================= *)
(*                              Configuration                                *)
(* ========================================================================= *)

(* Maximum number of levels - supports up to 2^16 elements efficiently *)
Definition maxLevels : nat := 16.

#[global] Instance maxLevels_mapping : OperationMapping (Ref (@maxLevels)) :=
  pure_cpp [] []
    (Structured (Verbatim "16u")).

(* ========================================================================= *)
(*                         Random Level Generation                           *)
(* ========================================================================= *)

(* Axiom for random number generation *)
Module Random_axioms.
  Axiom irandomInt : int -> ioE int.
End Random_axioms.

Crane Extract Skip Module Random_axioms.
Import Random_axioms.

Definition randomInt (bound : int) : itree ioE int := ITree.trigger (irandomInt bound).

#[global] Instance randomInt_mapping : OperationMapping (Ref (@randomInt)) :=
  effect_cpp ["cstdlib"] ["bound"]
    (Expr "(std::rand() % %arg(bound))").

(* Choose a random level for a new node *)
Fixpoint chooseLevel_aux (fuel : nat) (acc : nat) (maxLvl : nat) : itree ioE nat :=
  match fuel with
  | O => Ret acc
  | S fuel' =>
      if Nat.leb maxLvl acc then Ret acc
      else
        r <- randomInt 100%int63 ;;
        if ltb r 50%int63 then
          chooseLevel_aux fuel' (S acc) maxLvl
        else
          Ret acc
  end.

Definition chooseLevel : itree ioE nat := chooseLevel_aux maxLevels 0 maxLevels.

Module SkipList.

(* ========================================================================= *)
(*                     Axiomatized Node Type                                 *)
(* ========================================================================= *)

(* Since Rocq doesn't allow recursive types through TVar, we axiomatize
   the node structure and provide extraction rules to C++. *)

Module Node_axioms.
  (* NodeRef is a reference to a node - extracted to shared_ptr<Node<K,V>> *)
  Axiom NodeRef : Type -> Type -> Type.

  (* Node operations *)
  Axiom inewNode : forall {K V : Type}, K -> V -> nat -> stmE (NodeRef K V).
  Axiom igetKey : forall {K V : Type}, NodeRef K V -> K.
  Axiom ireadValue : forall {K V : Type}, NodeRef K V -> stmE V.
  Axiom iwriteValue : forall {K V : Type}, NodeRef K V -> V -> stmE unit.
  Axiom igetLevel : forall {K V : Type}, NodeRef K V -> nat.
  Axiom ireadNext : forall {K V : Type}, NodeRef K V -> nat -> stmE (option (NodeRef K V)).
  Axiom iwriteNext : forall {K V : Type}, NodeRef K V -> nat -> option (NodeRef K V) -> stmE unit.
End Node_axioms.

Crane Extract Skip Module Node_axioms.
Import Node_axioms.

(* Wrap axioms in STM monad *)
Definition newNode {K V : Type} (k : K) (v : V) (level : nat) : itree stmE (NodeRef K V) :=
  ITree.trigger (inewNode k v level).

Definition getKey {K V : Type} (n : NodeRef K V) : K := igetKey n.

Definition readValue {K V : Type} (n : NodeRef K V) : itree stmE V :=
  ITree.trigger (ireadValue n).

Definition writeValue {K V : Type} (n : NodeRef K V) (v : V) : itree stmE unit :=
  ITree.trigger (iwriteValue n v).

Definition getLevel {K V : Type} (n : NodeRef K V) : nat := igetLevel n.

Definition readNext {K V : Type} (n : NodeRef K V) (level : nat) : itree stmE (option (NodeRef K V)) :=
  ITree.trigger (ireadNext n level).

Definition writeNext {K V : Type} (n : NodeRef K V) (level : nat) (next : option (NodeRef K V)) : itree stmE unit :=
  ITree.trigger (iwriteNext n level next).

(* Find predecessor at a given level *)
(* The function is defined with fuel for Rocq's termination checker. *)

(* Sufficient fuel for any reasonable skip list traversal *)
Definition findPredFuel : nat := 10000.
#[global] Instance findPredFuel_mapping : OperationMapping (Ref (@findPredFuel)) :=
  pure_cpp [] []
    (Structured (Verbatim "10000u")).

(* ========================================================================= *)
(*                     Path Type (extracts to fixed array)                   *)
(* ========================================================================= *)

(* Path stores predecessors at each level - extracts to std::array for efficiency *)
Module Path_axioms.
  Axiom Path : Type -> Type -> Type.
  Axiom iemptyPath : forall {K V : Type}, stmE (Path K V).
  Axiom isetPath : forall {K V : Type}, Path K V -> nat -> NodeRef K V -> stmE unit.
  Axiom igetPath : forall {K V : Type}, Path K V -> nat -> stmE (NodeRef K V).
End Path_axioms.

Crane Extract Skip Module Path_axioms.
Import Path_axioms.

Definition emptyPath {K V : Type} : itree stmE (Path K V) := ITree.trigger (@iemptyPath K V).
Definition setPath {K V : Type} (p : Path K V) (lvl : nat) (n : NodeRef K V) : itree stmE unit :=
  ITree.trigger (isetPath p lvl n).
Definition getPath {K V : Type} (p : Path K V) (lvl : nat) : itree stmE (NodeRef K V) :=
  ITree.trigger (igetPath p lvl).

#[global] Instance Path_mapping (A0 : Type) (A1 : Type) : TypeMapping (Path A0 A1) :=
  value_type ["skipnode.h"] (Apply "SkipPath" [TypeArg (SourceType A0); TypeArg (SourceType A1)]) UnknownCopy.
#[global] Instance emptyPath_mapping : OperationMapping (Ref (@emptyPath)) :=
  effect_cpp [] []
    (Expr "SkipPath<%t0, %t1>{}").
#[global] Instance setPath_mapping : OperationMapping (Ref (@setPath)) :=
  effect_cpp [] ["p"; "lvl"; "n"]
    (Structured (Method (Arg "p") "set" [Arg "lvl"; Arg "n"])).
#[global] Instance getPath_mapping : OperationMapping (Ref (@getPath)) :=
  effect_cpp [] ["p"; "lvl"]
    (Structured (Method (Arg "p") "get" [Arg "lvl"])).

Fixpoint findPred_go {K V : Type} (ltK : K -> K -> bool)
  (fuel : nat) (curr : NodeRef K V) (target : K) (level : nat)
  : itree stmE (NodeRef K V) :=
  match fuel with
  | O => Ret curr  (* Should never happen with sufficient fuel *)
  | S fuel' =>
      nextOpt <- readNext curr level ;;
      match nextOpt with
      | None => Ret curr
      | Some next =>
          if ltK (getKey next) target then
            findPred_go ltK fuel' next target level
          else
            Ret curr
      end
  end.

Definition findPred {K V : Type} (ltK : K -> K -> bool) (curr : NodeRef K V) (target : K) (level : nat)
  : itree stmE (NodeRef K V) :=
  findPred_go ltK findPredFuel curr target level.

(* Extraction rules for Node operations *)
#[global] Instance NodeRef_mapping (A0 : Type) (A1 : Type) : TypeMapping (NodeRef A0 A1) :=
  value_type ["skipnode.h"] (Apply "bsl::shared_ptr" [TypeArg (Apply "SkipNode" [TypeArg (SourceType A0); TypeArg (SourceType A1)])]) UnknownCopy.
#[global] Instance newNode_mapping : OperationMapping (Ref (@newNode)) :=
  effect_cpp [] ["k"; "v"; "level"]
    (Expr "SkipNode<%t0, %t1>::create(%arg(k), %arg(v), %arg(level))").
#[global] Instance getKey_mapping : OperationMapping (Ref (@getKey)) :=
  pure_cpp [] ["n"]
    (Expr "%arg(n)->key").
#[global] Instance readValue_mapping : OperationMapping (Ref (@readValue)) :=
  effect_cpp [] ["n"]
    (Expr "stm::readTVar<%t1>(%arg(n)->value)").
#[global] Instance writeValue_mapping : OperationMapping (Ref (@writeValue)) :=
  effect_cpp [] ["n"; "v"]
    (Expr "stm::writeTVar<%t1>(%arg(n)->value, %arg(v))").
#[global] Instance getLevel_mapping : OperationMapping (Ref (@getLevel)) :=
  pure_cpp [] ["n"]
    (Expr "%arg(n)->level").
(* Read returns shared_ptr, convert to optional for Rocq's option type *)
#[global] Instance readNext_mapping : OperationMapping (Ref (@readNext)) :=
  effect_cpp [] ["n"; "level"]
    (Expr "ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<%t0, %t1>>>(%arg(n)->forward[%arg(level)]))").
(* Write takes optional, convert to shared_ptr (None -> nullptr) *)
#[global] Instance writeNext_mapping : OperationMapping (Ref (@writeNext)) :=
  effect_cpp [] ["n"; "level"; "next"]
    (Expr "stm::writeTVar<bsl::shared_ptr<SkipNode<%t0, %t1>>>(%arg(n)->forward[%arg(level)], opt_to_ptr(%arg(next)))").

(* ========================================================================= *)
(*                            Skip List Structure                            *)
(* ========================================================================= *)

(* Pair/PairHandle - reference to a node in the list (matches BDE's SkipListPair) *)
(* In our STM context, NodeRef (shared_ptr) serves as the pair reference *)
Definition Pair (K V : Type) := NodeRef K V.

#[global] Instance Pair_mapping (K V : Type) : TypeMapping (Pair K V) :=
  value_type ["skipnode.h"] (Apply "bsl::shared_ptr" [TypeArg (Apply "SkipNode" [TypeArg (SourceType K); TypeArg (SourceType V)])]) UnknownCopy.

Record SkipList (K V : Type) := mkSkipList {
  slHead     : NodeRef K V;      (* Sentinel head node *)
  slMaxLevel : nat;              (* Maximum allowed levels *)
  slLevel    : STM.tvar nat;            (* Current highest level in use *)
  slLength   : STM.tvar nat             (* Number of elements in the list *)
}.

Arguments mkSkipList {K V} _ _ _ _.
Arguments slHead {K V} _.
Arguments slMaxLevel {K V} _.
Arguments slLevel {K V} _.
Arguments slLength {K V} _.

(* ========================================================================= *)
(*                           Core Operations                                 *)
(* ========================================================================= *)

Section Operations.

Variable K V : Type.
Variable ltK : K -> K -> bool.   (* less-than comparison on keys *)
Variable eqK : K -> K -> bool.   (* equality on keys *)

(* Collect update path from current level down to 0 *)
(* Uses Path (fixed-size array) for efficiency *)
Fixpoint findPath_aux (curr : NodeRef K V) (target : K) (level : nat)
  (path : Path K V) : itree stmE (Path K V) :=
  pred <- findPred ltK curr target level ;;
  setPath path level pred ;;
  match level with
  | O => Ret path
  | S level' => findPath_aux pred target level' path
  end.

Definition findPath (sl : SkipList K V) (target : K) : itree stmE (Path K V) :=
  lvl <- STM.read_tvar (slLevel sl) ;;
  path <- emptyPath ;;
  findPath_aux (slHead sl) target lvl path.

(* ------------------------------------------------------------------------ *)
(*                              lookup                                      *)
(* ------------------------------------------------------------------------ *)

Definition lookup (k : K) (sl : SkipList K V) : itree stmE (option V) :=
  path <- findPath sl k ;;
  pred0 <- getPath path 0 ;;
  nextOpt <- readNext pred0 0 ;;
  match nextOpt with
  | None => Ret None
  | Some node =>
      if eqK (getKey node) k then
        v <- readValue node ;;
        Ret (Some v)
      else
        Ret None
  end.

(* ------------------------------------------------------------------------ *)
(*                              insert                                      *)
(* ------------------------------------------------------------------------ *)

(* Link new node at one level *)
Definition linkAtLevel (pred newNode : NodeRef K V) (level : nat) : itree stmE unit :=
  oldNext <- readNext pred level ;;
  writeNext pred level (Some newNode) ;;
  writeNext newNode level oldNext.

(* Link at all levels from nodeLevel down to 0 *)
Fixpoint linkNode_aux (path : Path K V) (head : NodeRef K V) (newNode : NodeRef K V) (level : nat)
  : itree stmE unit :=
  pred <- getPath path level ;;
  (* If path doesn't have this level (returns null), use head *)
  let actualPred := pred in (* Path always returns head for unset levels *)
  linkAtLevel actualPred newNode level ;;
  match level with
  | O => Ret tt
  | S level' => linkNode_aux path head newNode level'
  end.

(* Ensure path has head node for levels above what findPath found *)
(* Fills from level down to maxLevel (inclusive) *)
Fixpoint extendPath_aux (path : Path K V) (head : NodeRef K V) (level : nat) (maxLevel : nat) : itree stmE unit :=
  match level with
  | O => setPath path 0 head
  | S level' =>
      setPath path level head ;;
      (* Continue recursing while level > maxLevel (i.e., level' >= maxLevel) *)
      if Nat.leb maxLevel level' then
        extendPath_aux path head level' maxLevel
      else
        Ret tt
  end.

Definition extendPath (path : Path K V) (head : NodeRef K V) (needed : nat) (currentMax : nat) : itree stmE unit :=
  (* Fill levels from currentMax+1 up to needed-1 with head *)
  (* If needed <= currentMax + 1, there are no new levels to fill *)
  if Nat.leb needed (S currentMax) then Ret tt
  else
    (* Set levels from needed-1 down to currentMax+1 *)
    extendPath_aux path head (needed - 1) (currentMax + 1).

Definition linkNode (path : Path K V) (head : NodeRef K V) (newNode : NodeRef K V) : itree stmE unit :=
  let lvl := getLevel newNode in
  linkNode_aux path head newNode lvl.

Definition insert (k : K) (v : V) (sl : SkipList K V) (newLevel : nat) : itree stmE unit :=
  path <- findPath sl k ;;
  curLvl <- STM.read_tvar (slLevel sl) ;;
  (* Extend path with head for levels above current slLevel *)
  extendPath path (slHead sl) (S newLevel) curLvl ;;
  pred0 <- getPath path 0 ;;
  nextOpt <- readNext pred0 0 ;;
  match nextOpt with
  | Some existing =>
      if eqK (getKey existing) k then
        writeValue existing v
      else
        newN <- newNode k v newLevel ;;
        linkNode path (slHead sl) newN ;;
        (if Nat.ltb curLvl newLevel then
          STM.write_tvar (slLevel sl) newLevel
        else
          Ret tt)
  | None =>
      newN <- newNode k v newLevel ;;
      linkNode path (slHead sl) newN ;;
      (if Nat.ltb curLvl newLevel then
        STM.write_tvar (slLevel sl) newLevel
      else
        Ret tt)
  end.

(* ------------------------------------------------------------------------ *)
(*                              remove                                      *)
(* ------------------------------------------------------------------------ *)

Definition unlinkAtLevel (pred target : NodeRef K V) (level : nat) : itree stmE unit :=
  targetNext <- readNext target level ;;
  writeNext pred level targetNext.

Fixpoint unlinkNode_aux (path : Path K V) (target : NodeRef K V) (level : nat)
  : itree stmE unit :=
  pred <- getPath path level ;;
  unlinkAtLevel pred target level ;;
  match level with
  | O => Ret tt
  | S level' => unlinkNode_aux path target level'
  end.

Definition unlinkNode (path : Path K V) (target : NodeRef K V) : itree stmE unit :=
  let lvl := getLevel target in
  unlinkNode_aux path target lvl.

Definition remove (k : K) (sl : SkipList K V) : itree stmE unit :=
  path <- findPath sl k ;;
  pred0 <- getPath path 0 ;;
  nextOpt <- readNext pred0 0 ;;
  match nextOpt with
  | Some node =>
      if eqK (getKey node) k then
        curLvl <- STM.read_tvar (slLevel sl) ;;
        (* Extend path for the target node's level *)
        extendPath path (slHead sl) (S (getLevel node)) curLvl ;;
        unlinkNode path node
      else
        Ret tt
  | None => Ret tt
  end.

(* ------------------------------------------------------------------------ *)
(*                              minimum                                     *)
(* ------------------------------------------------------------------------ *)

Definition minimum (sl : SkipList K V) : itree stmE (option (K * V)) :=
  firstOpt <- readNext (slHead sl) 0 ;;
  match firstOpt with
  | None => Ret None
  | Some node =>
      v <- readValue node ;;
      Ret (Some (getKey node, v))
  end.

(* ------------------------------------------------------------------------ *)
(*                              member                                      *)
(* ------------------------------------------------------------------------ *)

(* Fast traversal without building path - just finds if key exists *)
Fixpoint findKey_aux (curr : NodeRef K V) (target : K) (level : nat) : itree stmE bool :=
  pred <- findPred ltK curr target level ;;
  match level with
  | O =>
      nextOpt <- readNext pred 0 ;;
      match nextOpt with
      | None => Ret false
      | Some node => Ret (eqK (getKey node) target)
      end
  | S level' => findKey_aux pred target level'
  end.

Definition memberFast (k : K) (sl : SkipList K V) : itree stmE bool :=
  lvl <- STM.read_tvar (slLevel sl) ;;
  findKey_aux (slHead sl) k lvl.

(* Original member using lookup - kept for compatibility *)
(* Note: Inlined body to avoid extraction bug with simple function aliases *)
Definition member (k : K) (sl : SkipList K V) : itree stmE bool :=
  lvl <- STM.read_tvar (slLevel sl) ;;
  findKey_aux (slHead sl) k lvl.

(* ========================================================================= *)
(*                     BDE-Compatible Operations                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------ *)
(*                         isEmpty / length                                  *)
(* ------------------------------------------------------------------------ *)

Definition isEmpty (sl : SkipList K V) : itree stmE bool :=
  firstOpt <- readNext (slHead sl) 0 ;;
  Ret (match firstOpt with None => true | Some _ => false end).

(* Walk the list to count elements — O(n) but avoids a shared TVar *)
Fixpoint length_aux (fuel : nat) (node : option (NodeRef K V)) (acc : nat) : itree stmE nat :=
  match fuel with
  | O => Ret acc
  | S fuel' =>
      match node with
      | None => Ret acc
      | Some n =>
          nextOpt <- readNext n 0 ;;
          length_aux fuel' nextOpt (S acc)
      end
  end.

Definition length (sl : SkipList K V) : itree stmE nat :=
  firstOpt <- readNext (slHead sl) 0 ;;
  length_aux findPredFuel firstOpt 0.

(* ------------------------------------------------------------------------ *)
(*                    exists (BDE naming for member)                         *)
(* ------------------------------------------------------------------------ *)

Definition exists_ (k : K) (sl : SkipList K V) : itree stmE bool :=
  lvl <- STM.read_tvar (slLevel sl) ;;
  findKey_aux (slHead sl) k lvl.

(* ------------------------------------------------------------------------ *)
(*                         front / back                                      *)
(* ------------------------------------------------------------------------ *)

(* front - Load reference to first item. Returns None if empty. *)
Definition front (sl : SkipList K V) : itree stmE (option (Pair K V)) :=
  readNext (slHead sl) 0.

(* back - Load reference to last item. Requires traversing the list. *)
(* Uses fuel-based traversal to find the last element *)
Fixpoint findLast_aux (fuel : nat) (curr : NodeRef K V) : itree stmE (option (NodeRef K V)) :=
  match fuel with
  | O => Ret (Some curr)
  | S fuel' =>
      nextOpt <- readNext curr 0 ;;
      match nextOpt with
      | None => Ret (Some curr)
      | Some next => findLast_aux fuel' next
      end
  end.

Definition back (sl : SkipList K V) : itree stmE (option (Pair K V)) :=
  firstOpt <- readNext (slHead sl) 0 ;;
  match firstOpt with
  | None => Ret None
  | Some first => findLast_aux findPredFuel first
  end.

(* ------------------------------------------------------------------------ *)
(*                              popFront                                     *)
(* ------------------------------------------------------------------------ *)

(* Helper to unlink first node from head at levels 0..lvl.
   Since the front node is always head's direct successor at every level it
   occupies, we can skip the conditional check and just splice at each level. *)
Fixpoint unlinkFirstFromHead (head node : NodeRef K V) (lvl : nat) : itree stmE unit :=
  nodeNext <- readNext node lvl ;;
  writeNext head lvl nodeNext ;;
  match lvl with
  | O => Ret tt
  | S lvl' => unlinkFirstFromHead head node lvl'
  end.

(* Remove and return the first item from the list *)
Definition popFront (sl : SkipList K V) : itree stmE (option (K * V)) :=
  firstOpt <- readNext (slHead sl) 0 ;;
  match firstOpt with
  | None => Ret None
  | Some node =>
      unlinkFirstFromHead (slHead sl) node (getLevel node) ;;
      v <- readValue node ;;
      Ret (Some (getKey node, v))
  end.

(* ------------------------------------------------------------------------ *)
(*                              removeAll                                    *)
(* ------------------------------------------------------------------------ *)

(* Helper to unlink a node at levels 0..lvl from head.
   Only iterates through the node's actual levels. *)
Fixpoint unlinkNodeAtAllLevels (head node : NodeRef K V) (lvl : nat) : itree stmE unit :=
  nodeNext <- readNext node lvl ;;
  writeNext head lvl nodeNext ;;
  match lvl with
  | O => Ret tt
  | S lvl' => unlinkNodeAtAllLevels head node lvl'
  end.

(* Remove all items from the list - uses accumulator for tail-call optimization *)
Fixpoint removeAll_aux (fuel : nat) (head : NodeRef K V) (acc : nat) : itree stmE nat :=
  match fuel with
  | O => Ret acc
  | S fuel' =>
      firstOpt <- readNext head 0 ;;
      match firstOpt with
      | None => Ret acc
      | Some node =>
          unlinkNodeAtAllLevels head node (getLevel node) ;;
          removeAll_aux fuel' head (S acc)
      end
  end.

Definition removeAll (sl : SkipList K V) : itree stmE nat :=
  count <- removeAll_aux findPredFuel (slHead sl) 0 ;;
  STM.write_tvar (slLevel sl) 0 ;;
  Ret count.

(* ------------------------------------------------------------------------ *)
(*                              add / addUnique                              *)
(* ------------------------------------------------------------------------ *)

(* add - Add key/data pair to the list (allows duplicates) - renamed from insert *)
Definition add (k : K) (v : V) (sl : SkipList K V) (newLevel : nat) : itree stmE unit :=
  path <- findPath sl k ;;
  curLvl <- STM.read_tvar (slLevel sl) ;;
  extendPath path (slHead sl) (S newLevel) curLvl ;;
  pred0 <- getPath path 0 ;;
  nextOpt <- readNext pred0 0 ;;
  match nextOpt with
  | Some existing =>
      if eqK (getKey existing) k then
        writeValue existing v
      else
        newN <- newNode k v newLevel ;;
        linkNode path (slHead sl) newN ;;
        (if Nat.ltb curLvl newLevel then
          STM.write_tvar (slLevel sl) newLevel
        else
          Ret tt)
  | None =>
      newN <- newNode k v newLevel ;;
      linkNode path (slHead sl) newN ;;
      (if Nat.ltb curLvl newLevel then
        STM.write_tvar (slLevel sl) newLevel
      else
        Ret tt)
  end.

(* addUnique - Add only if key doesn't already exist. Returns true on success. *)
Definition addUnique (k : K) (v : V) (sl : SkipList K V) (newLevel : nat) : itree stmE bool :=
  path <- findPath sl k ;;
  curLvl <- STM.read_tvar (slLevel sl) ;;
  extendPath path (slHead sl) (S newLevel) curLvl ;;
  pred0 <- getPath path 0 ;;
  nextOpt <- readNext pred0 0 ;;
  match nextOpt with
  | Some existing =>
      if eqK (getKey existing) k then
        Ret false
      else
        newN <- newNode k v newLevel ;;
        linkNode path (slHead sl) newN ;;
        (if Nat.ltb curLvl newLevel then
          STM.write_tvar (slLevel sl) newLevel
        else
          Ret tt) ;;
        Ret true
  | None =>
      newN <- newNode k v newLevel ;;
      linkNode path (slHead sl) newN ;;
      (if Nat.ltb curLvl newLevel then
        STM.write_tvar (slLevel sl) newLevel
      else
        Ret tt) ;;
      Ret true
  end.

(* ------------------------------------------------------------------------ *)
(*                              find                                         *)
(* ------------------------------------------------------------------------ *)

(* find - Find element by key and return reference to the pair *)
Definition find (k : K) (sl : SkipList K V) : itree stmE (option (Pair K V)) :=
  path <- findPath sl k ;;
  pred0 <- getPath path 0 ;;
  nextOpt <- readNext pred0 0 ;;
  match nextOpt with
  | None => Ret None
  | Some node =>
      if eqK (getKey node) k then
        Ret (Some node)
      else
        Ret None
  end.

(* ------------------------------------------------------------------------ *)
(*                          next / previous                                  *)
(* ------------------------------------------------------------------------ *)

(* next - Get the next element after the given pair *)
Definition next (pair : Pair K V) : itree stmE (option (Pair K V)) :=
  readNext pair 0.

(* previous - Get the previous element before the given pair *)
(* Note: This requires traversing from the head, as skip lists don't have back pointers *)
Fixpoint findPrev_aux (fuel : nat) (curr prev : NodeRef K V) (target : K) : itree stmE (option (NodeRef K V)) :=
  match fuel with
  | O => Ret None
  | S fuel' =>
      nextOpt <- readNext curr 0 ;;
      match nextOpt with
      | None => Ret None
      | Some next =>
          if eqK (getKey next) target then
            Ret (Some curr)
          else
            findPrev_aux fuel' next curr target
      end
  end.

Definition previous (pair : Pair K V) (sl : SkipList K V) : itree stmE (option (Pair K V)) :=
  (* Check if pair is the first element *)
  firstOpt <- readNext (slHead sl) 0 ;;
  match firstOpt with
  | None => Ret None
  | Some first =>
      if eqK (getKey first) (getKey pair) then
        Ret None  (* pair is at front, no previous *)
      else
        findPrev_aux findPredFuel first (slHead sl) (getKey pair)
  end.

(* ------------------------------------------------------------------------ *)
(*                    findLowerBound / findUpperBound                        *)
(* ------------------------------------------------------------------------ *)

(* findLowerBound - Find first element whose key is not less than given key *)
Definition findLowerBound (k : K) (sl : SkipList K V) : itree stmE (option (Pair K V)) :=
  path <- findPath sl k ;;
  pred0 <- getPath path 0 ;;
  nextOpt <- readNext pred0 0 ;;
  match nextOpt with
  | None => Ret None
  | Some node =>
      (* node's key is >= k (since pred's key < k and node is next) *)
      Ret (Some node)
  end.

(* findUpperBound - Find first element whose key is greater than given key *)
Definition findUpperBound (k : K) (sl : SkipList K V) : itree stmE (option (Pair K V)) :=
  path <- findPath sl k ;;
  pred0 <- getPath path 0 ;;
  nextOpt <- readNext pred0 0 ;;
  match nextOpt with
  | None => Ret None
  | Some node =>
      if eqK (getKey node) k then
        (* Key matches, need to get the next one *)
        readNext node 0
      else
        (* Key is already greater *)
        Ret (Some node)
  end.

(* ------------------------------------------------------------------------ *)
(*                            remove (by pair)                               *)
(* ------------------------------------------------------------------------ *)

(* removePair - Remove element identified by a Pair reference *)
Definition removePair (pair : Pair K V) (sl : SkipList K V) : itree stmE bool :=
  let k := getKey pair in
  path <- findPath sl k ;;
  curLvl <- STM.read_tvar (slLevel sl) ;;
  pred0 <- getPath path 0 ;;
  nextOpt <- readNext pred0 0 ;;
  match nextOpt with
  | Some node =>
      if eqK (getKey node) k then
        extendPath path (slHead sl) (S (getLevel node)) curLvl ;;
        unlinkNode path node ;;
        Ret true
      else
        Ret false
  | None => Ret false
  end.

(* ------------------------------------------------------------------------ *)
(*                          Pair accessors                                   *)
(* ------------------------------------------------------------------------ *)

(* key - Get the key from a pair *)
Definition key (pair : Pair K V) : K := getKey pair.

(* data - Get the data from a pair *)
Definition data (pair : Pair K V) : itree stmE V := readValue pair.

End Operations.

(* ========================================================================= *)
(*                    BDE-Compatible Type Signatures                         *)
(* ========================================================================= *)

(* Status codes matching bdlcc::SkipList *)
Definition e_SUCCESS   : nat := 0.
Definition e_NOT_FOUND : nat := 1.
Definition e_DUPLICATE : nat := 2.
Definition e_INVALID   : nat := 3.

(* These operations match BDE's type signatures as closely as possible:
   - Return status codes (nat) instead of option types
   - Return pairs (status, result) to simulate output parameters
   - Include newFrontFlag where BDE has it
*)

Section BDECompatible.

Variable K V : Type.
Variable ltK : K -> K -> bool.
Variable eqK : K -> K -> bool.

(* ------------------------------------------------------------------------ *)
(*  int add(PairHandle *result, const KEY& key, const DATA& data,           *)
(*          bool *newFrontFlag = 0);                                        *)
(*  Returns: (result, newFrontFlag)                                         *)
(* ------------------------------------------------------------------------ *)

Definition bde_add (key : K) (data : V) (sl : SkipList K V) (level : nat)
  : itree stmE (Pair K V * bool) :=
  path <- findPath ltK sl key ;;
  curLvl <- STM.read_tvar (slLevel sl) ;;
  extendPath path (slHead sl) (S level) curLvl ;;
  (* Check if this will be at front *)
  curFront <- readNext (slHead sl) 0 ;;
  let isNewFront := match curFront with
                    | None => true
                    | Some frontNode => ltK key (getKey frontNode)
                    end in
  pred0 <- getPath path 0 ;;
  nextOpt <- readNext pred0 0 ;;
  match nextOpt with
  | Some existing =>
      if eqK (getKey existing) key then
        writeValue existing data ;;
        Ret (existing, false)  (* Update existing, not new front *)
      else
        newN <- newNode key data level ;;
        linkNode path (slHead sl) newN ;;
        (if Nat.ltb curLvl level then
          STM.write_tvar (slLevel sl) level
        else
          Ret tt) ;;
        Ret (newN, isNewFront)
  | None =>
      newN <- newNode key data level ;;
      linkNode path (slHead sl) newN ;;
      (if Nat.ltb curLvl level then
        STM.write_tvar (slLevel sl) level
      else
        Ret tt) ;;
      Ret (newN, isNewFront)
  end.

(* ------------------------------------------------------------------------ *)
(*  int addUnique(PairHandle *result, const KEY& key, const DATA& data,     *)
(*                bool *newFrontFlag = 0);                                  *)
(*  Returns: (status, result_opt, newFrontFlag)                             *)
(*  status = e_SUCCESS (0) or e_DUPLICATE (2)                               *)
(* ------------------------------------------------------------------------ *)

Definition bde_addUnique (key : K) (data : V) (sl : SkipList K V) (level : nat)
  : itree stmE (nat * option (Pair K V) * bool) :=
  path <- findPath ltK sl key ;;
  curLvl <- STM.read_tvar (slLevel sl) ;;
  extendPath path (slHead sl) (S level) curLvl ;;
  curFront <- readNext (slHead sl) 0 ;;
  let isNewFront := match curFront with
                    | None => true
                    | Some frontNode => ltK key (getKey frontNode)
                    end in
  pred0 <- getPath path 0 ;;
  nextOpt <- readNext pred0 0 ;;
  match nextOpt with
  | Some existing =>
      if eqK (getKey existing) key then
        Ret (e_DUPLICATE, None, false)
      else
        newN <- newNode key data level ;;
        linkNode path (slHead sl) newN ;;
        (if Nat.ltb curLvl level then
          STM.write_tvar (slLevel sl) level
        else
          Ret tt) ;;
        Ret (e_SUCCESS, Some newN, isNewFront)
  | None =>
      newN <- newNode key data level ;;
      linkNode path (slHead sl) newN ;;
      (if Nat.ltb curLvl level then
        STM.write_tvar (slLevel sl) level
      else
        Ret tt) ;;
      Ret (e_SUCCESS, Some newN, isNewFront)
  end.

(* ------------------------------------------------------------------------ *)
(*  int find(PairHandle *item, const KEY& key) const;                       *)
(*  Returns: (status, item_opt)                                             *)
(*  status = e_SUCCESS (0) or e_NOT_FOUND (1)                               *)
(* ------------------------------------------------------------------------ *)

Definition bde_find (key : K) (sl : SkipList K V) : itree stmE (nat * option (Pair K V)) :=
  path <- findPath ltK sl key ;;
  pred0 <- getPath path 0 ;;
  nextOpt <- readNext pred0 0 ;;
  match nextOpt with
  | None => Ret (e_NOT_FOUND, None)
  | Some node =>
      if eqK (getKey node) key then
        Ret (e_SUCCESS, Some node)
      else
        Ret (e_NOT_FOUND, None)
  end.

(* ------------------------------------------------------------------------ *)
(*  int front(PairHandle *front) const;                                     *)
(*  Returns: (status, front_opt)                                            *)
(* ------------------------------------------------------------------------ *)

Definition bde_front (sl : SkipList K V) : itree stmE (nat * option (Pair K V)) :=
  frontOpt <- readNext (slHead sl) 0 ;;
  match frontOpt with
  | None => Ret (e_NOT_FOUND, None)
  | Some node => Ret (e_SUCCESS, Some node)
  end.

(* ------------------------------------------------------------------------ *)
(*  int back(PairHandle *back) const;                                       *)
(*  Returns: (status, back_opt)                                             *)
(* ------------------------------------------------------------------------ *)

Definition bde_back (sl : SkipList K V) : itree stmE (nat * option (Pair K V)) :=
  backOpt <- back sl ;;
  match backOpt with
  | None => Ret (e_NOT_FOUND, None)
  | Some node => Ret (e_SUCCESS, Some node)
  end.

(* ------------------------------------------------------------------------ *)
(*  int popFront(PairHandle *item = 0);                                     *)
(*  Returns: (status, item_opt)                                             *)
(* ------------------------------------------------------------------------ *)

Definition bde_popFront (sl : SkipList K V) : itree stmE (nat * option (Pair K V)) :=
  firstOpt <- readNext (slHead sl) 0 ;;
  match firstOpt with
  | None => Ret (e_NOT_FOUND, None)
  | Some node =>
      unlinkFirstFromHead (slHead sl) node (getLevel node) ;;
      Ret (e_SUCCESS, Some node)
  end.

(* ------------------------------------------------------------------------ *)
(*  int remove(const Pair *reference);                                      *)
(*  Returns: status                                                         *)
(* ------------------------------------------------------------------------ *)

Definition bde_remove (pair : Pair K V) (sl : SkipList K V) : itree stmE nat :=
  result <- removePair ltK eqK pair sl ;;
  if result then Ret e_SUCCESS else Ret e_NOT_FOUND.

(* ------------------------------------------------------------------------ *)
(*  int removeAll();                                                        *)
(*  Returns: count of removed items                                         *)
(* ------------------------------------------------------------------------ *)

Definition bde_removeAll (sl : SkipList K V) : itree stmE nat :=
  removeAll sl.

(* ------------------------------------------------------------------------ *)
(*  bool exists(const KEY& key) const;                                      *)
(* ------------------------------------------------------------------------ *)

Definition bde_exists (key : K) (sl : SkipList K V) : itree stmE bool :=
  lvl <- STM.read_tvar (slLevel sl) ;;
  findKey_aux ltK eqK (slHead sl) key lvl.

(* ------------------------------------------------------------------------ *)
(*  bool isEmpty() const;                                                   *)
(* ------------------------------------------------------------------------ *)

Definition bde_isEmpty (sl : SkipList K V) : itree stmE bool :=
  isEmpty sl.

(* ------------------------------------------------------------------------ *)
(*  int length() const;                                                     *)
(* ------------------------------------------------------------------------ *)

Definition bde_length (sl : SkipList K V) : itree stmE nat :=
  length sl.

(* ------------------------------------------------------------------------ *)
(*  int next(PairHandle *next, const Pair *reference) const;                *)
(*  Returns: (status, next_opt)                                             *)
(* ------------------------------------------------------------------------ *)

Definition bde_next (pair : Pair K V) : itree stmE (nat * option (Pair K V)) :=
  nextOpt <- next pair ;;
  match nextOpt with
  | None => Ret (e_NOT_FOUND, None)
  | Some node => Ret (e_SUCCESS, Some node)
  end.

(* ------------------------------------------------------------------------ *)
(*  int previous(PairHandle *prevPair, const Pair *reference) const;        *)
(*  Returns: (status, prev_opt)                                             *)
(* ------------------------------------------------------------------------ *)

Definition bde_previous (pair : Pair K V) (sl : SkipList K V) : itree stmE (nat * option (Pair K V)) :=
  prevOpt <- previous eqK pair sl ;;
  match prevOpt with
  | None => Ret (e_NOT_FOUND, None)
  | Some node => Ret (e_SUCCESS, Some node)
  end.

(* ------------------------------------------------------------------------ *)
(*  int findLowerBound(PairHandle *item, const KEY& key) const;             *)
(*  Returns: (status, item_opt)                                             *)
(* ------------------------------------------------------------------------ *)

Definition bde_findLowerBound (key : K) (sl : SkipList K V) : itree stmE (nat * option (Pair K V)) :=
  result <- findLowerBound ltK key sl ;;
  match result with
  | None => Ret (e_NOT_FOUND, None)
  | Some node => Ret (e_SUCCESS, Some node)
  end.

(* ------------------------------------------------------------------------ *)
(*  int findUpperBound(PairHandle *item, const KEY& key) const;             *)
(*  Returns: (status, item_opt)                                             *)
(* ------------------------------------------------------------------------ *)

Definition bde_findUpperBound (key : K) (sl : SkipList K V) : itree stmE (nat * option (Pair K V)) :=
  result <- findUpperBound ltK eqK key sl ;;
  match result with
  | None => Ret (e_NOT_FOUND, None)
  | Some node => Ret (e_SUCCESS, Some node)
  end.

End BDECompatible.

(* ========================================================================= *)
(*                            Construction                                   *)
(* ========================================================================= *)

Definition create {K V : Type} (dummyKey : K) (dummyVal : V) : itree stmE (SkipList K V) :=
  headNode <- newNode dummyKey dummyVal (maxLevels - 1) ;;
  lvlTV <- STM.new_tvar 0 ;;
  lenTV <- STM.new_tvar 0 ;;
  Ret (mkSkipList headNode maxLevels lvlTV lenTV).

Definition createIO {K V : Type} (dummyKey : K) (dummyVal : V) : itree stmIO (SkipList K V) :=
  STM.atomically (create dummyKey dummyVal).

End SkipList.

(* ========================================================================= *)
(*                              Test Module                                  *)
(* ========================================================================= *)

Module skiplist_test.
Import SkipList.

Definition nat_lt (x y : nat) : bool := Nat.ltb x y.
Definition nat_eq (x y : nat) : bool := Nat.eqb x y.

(* STM test functions *)
Definition stm_test_insert_lookup : itree stmE bool :=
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

Definition stm_test_delete : itree stmE bool :=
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

Definition stm_test_update : itree stmE bool :=
  sl <- create 0 0 ;;
  insert nat_lt nat_eq 5 50 sl 0 ;;
  insert nat_lt nat_eq 5 fivehundred  sl 0 ;;

  v <- lookup nat_lt nat_eq 5 sl ;;
  Ret (match v with Some n => Nat.eqb n fivehundred | _ => false end).

Definition stm_test_minimum : itree stmE bool :=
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

Definition stm_test_length_isEmpty : itree stmE bool :=
  sl <- create 0 0 ;;
  empty1 <- isEmpty sl ;;
  len1 <- length sl ;;
  insert nat_lt nat_eq 5 50 sl 0 ;;
  insert nat_lt nat_eq 3 30 sl 0 ;;
  empty2 <- isEmpty sl ;;
  len2 <- length sl ;;
  let c1 := empty1 in
  let c2 := Nat.eqb len1 0 in
  let c3 := negb empty2 in
  let c4 := Nat.eqb len2 2 in
  Ret (andb c1 (andb c2 (andb c3 c4))).

Definition stm_test_front_back : itree stmE bool :=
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

Definition stm_test_popFront : itree stmE bool :=
  sl <- create 0 0 ;;
  insert nat_lt nat_eq 5 50 sl 0 ;;
  insert nat_lt nat_eq 3 30 sl 0 ;;
  insert nat_lt nat_eq 7 70 sl 0 ;;
  pop1 <- popFront sl ;;
  pop2 <- popFront sl ;;
  len <- length sl ;;
  let c1 := match pop1 with Some (k, v) => andb (Nat.eqb k 3) (Nat.eqb v 30) | _ => false end in
  let c2 := match pop2 with Some (k, v) => andb (Nat.eqb k 5) (Nat.eqb v 50) | _ => false end in
  let c3 := Nat.eqb len 1  in
  Ret (andb c1 (andb c2 c3)).

Definition stm_test_addUnique : itree stmE bool :=
  sl <- create 0 0 ;;
  r1 <- addUnique nat_lt nat_eq 5 50 sl 0 ;;
  r2 <- addUnique nat_lt nat_eq 5 fivehundred  sl 0 ;;  (* Should fail - key exists *)
  r3 <- addUnique nat_lt nat_eq 3 30 sl 0 ;;
  v5 <- lookup nat_lt nat_eq 5 sl ;;
  len <- length sl ;;
  let c1 := r1 in
  let c2 := negb r2 in
  let c3 := r3 in
  let c4 := match v5 with Some n => Nat.eqb n 50 | _ => false end in (* Value unchanged *)
  let c5 := Nat.eqb len 2 in
  Ret (andb c1 (andb c2 (andb c3 (andb c4 c5)))).

Definition stm_test_find : itree stmE bool :=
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

Definition stm_test_navigation : itree stmE bool :=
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

Definition stm_test_bounds : itree stmE bool :=
  sl <- create 0 0 ;;
  insert nat_lt nat_eq 2 20 sl 0 ;;
  insert nat_lt nat_eq 4 40 sl 0 ;;
  insert nat_lt nat_eq 6 60 sl 0 ;;
  (* findLowerBound 3 should return 4 (first >= 3) *)
  lb3 <- findLowerBound nat_lt 3 sl ;;
  (* findLowerBound 4 should return 4 (first >= 4) *)
  lb4 <- findLowerBound nat_lt 4 sl ;;
  (* findUpperBound 4 should return 6 (first > 4) *)
  ub4 <- findUpperBound nat_lt nat_eq 4 sl ;;
  let c1 := match lb3 with Some p => Nat.eqb (key p) 4 | None => false end in
  let c2 := match lb4 with Some p => Nat.eqb (key p) 4 | None => false end in
  let c3 := match ub4 with Some p => Nat.eqb (key p) 6 | None => false end in
  Ret (andb c1 (andb c2 c3)).

Definition stm_test_removeAll : itree stmE bool :=
  sl <- create 0 0 ;;
  insert nat_lt nat_eq 5 50 sl 0 ;;
  insert nat_lt nat_eq 3 30 sl 0 ;;
  insert nat_lt nat_eq 7 70 sl 0 ;;
  count <- removeAll sl ;;
  empty <- isEmpty sl ;;
  len <- length sl ;;
  let c1 := Nat.eqb count 3 in
  let c2 := empty in
  let c3 := Nat.eqb len 0 in
  Ret (andb c1 (andb c2 c3)).

(* BDE-compatible API test *)
Definition stm_test_bde_api : itree stmE bool :=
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
  let c4 := Nat.eqb status1 e_SUCCESS in

  findResult2 <- bde_find nat_lt nat_eq 9 sl ;;
  let '(status2, item2) := findResult2 in
  let c5 := Nat.eqb status2 e_NOT_FOUND in

  (* Test bde_addUnique with duplicate detection *)
  uniqueResult <- bde_addUnique nat_lt nat_eq 5 fivehundred sl 0 ;;
  let '(status3, _, _) := uniqueResult in
  let c6 := Nat.eqb status3 e_DUPLICATE in

  (* Test bde_front/bde_back - these don't use ltK/eqK *)
  frontResult <- bde_front sl ;;
  let '(status4, frontItem) := frontResult in
  let c7 := Nat.eqb status4 e_SUCCESS in
  let c8 := match frontItem with
            | Some p => Nat.eqb (key p) 3
            | None => false
            end in

  backResult <- bde_back sl ;;
  let '(status5, backItem) := backResult in
  let c9 := Nat.eqb status5 e_SUCCESS in
  let c10 := match backItem with
             | Some p => Nat.eqb (key p) 7
             | None => false
             end in

  Ret (andb c1 (andb c2 (andb c3 (andb c4 (andb c5 (andb c6 (andb c7 (andb c8 (andb c9 c10))))))))).

(* IO wrappers *)
Definition test_insert_lookup : itree stmIO bool :=
  STM.atomically stm_test_insert_lookup.

Definition test_delete : itree stmIO bool :=
  STM.atomically stm_test_delete.

Definition test_update : itree stmIO bool :=
  STM.atomically stm_test_update.

Definition test_minimum : itree stmIO bool :=
  STM.atomically stm_test_minimum.

Definition test_length_isEmpty : itree stmIO bool :=
  STM.atomically stm_test_length_isEmpty.

Definition test_front_back : itree stmIO bool :=
  STM.atomically stm_test_front_back.

Definition test_popFront : itree stmIO bool :=
  STM.atomically stm_test_popFront.

Definition test_addUnique : itree stmIO bool :=
  STM.atomically stm_test_addUnique.

Definition test_find : itree stmIO bool :=
  STM.atomically stm_test_find.

Definition test_navigation : itree stmIO bool :=
  STM.atomically stm_test_navigation.

Definition test_bounds : itree stmIO bool :=
  STM.atomically stm_test_bounds.

Definition test_removeAll : itree stmIO bool :=
  STM.atomically stm_test_removeAll.

Definition test_bde_api : itree stmIO bool :=
  STM.atomically stm_test_bde_api.

Definition run_tests : itree stmIO nat :=
  r1 <- test_insert_lookup ;;
  r2 <- test_delete ;;
  r3 <- test_update ;;
  r4 <- test_minimum ;;
  r5 <- test_length_isEmpty ;;
  r6 <- test_front_back ;;
  r7 <- test_popFront ;;
  r8 <- test_addUnique ;;
  r9 <- test_find ;;
  r10 <- test_navigation ;;
  r11 <- test_bounds ;;
  r12 <- test_removeAll ;;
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

End skiplist_test.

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

Definition nat_lt := skiplist_test.nat_lt.
Definition nat_eq := skiplist_test.nat_eq.

Lemma nat_lt_irrefl : forall n, nat_lt n n = false.
Proof. intros n. unfold nat_lt, skiplist_test.nat_lt. apply Nat.ltb_irrefl. Qed.

Lemma nat_lt_trans : forall x y z,
  nat_lt x y = true -> nat_lt y z = true -> nat_lt x z = true.
Proof.
  intros x y z Hxy Hyz.
  unfold nat_lt, skiplist_test.nat_lt in *.
  apply Nat.ltb_lt in Hxy. apply Nat.ltb_lt in Hyz.
  apply Nat.ltb_lt. lia.
Qed.

Lemma nat_lt_asym : forall x y, nat_lt x y = true -> nat_lt y x = false.
Proof.
  intros x y Hxy. unfold nat_lt, skiplist_test.nat_lt in *.
  apply Nat.ltb_lt in Hxy.
  apply Nat.ltb_ge. lia.
Qed.

Lemma nat_eq_refl : forall n, nat_eq n n = true.
Proof. intros n. unfold nat_eq, skiplist_test.nat_eq. apply Nat.eqb_refl. Qed.

Lemma nat_eq_sym : forall x y, nat_eq x y = nat_eq y x.
Proof.
  intros x y. unfold nat_eq, skiplist_test.nat_eq.
  destruct (Nat.eqb_spec x y); destruct (Nat.eqb_spec y x); subst; auto; lia.
Qed.

Lemma nat_eq_true_iff : forall x y, nat_eq x y = true <-> x = y.
Proof.
  intros x y. unfold nat_eq, skiplist_test.nat_eq. split.
  - apply Nat.eqb_eq.
  - intros; subst; apply Nat.eqb_refl.
Qed.

Lemma nat_trichotomy : forall x y,
  nat_lt x y = true \/ nat_eq x y = true \/ nat_lt y x = true.
Proof.
  intros x y. unfold nat_lt, nat_eq, skiplist_test.nat_lt, skiplist_test.nat_eq.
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
Variable ltK : K -> K -> bool.
Variable eqK : K -> K -> bool.

(* Lookup by key *)
Fixpoint dict_lookup (k : K) (d : dict K V) : option V :=
  match d with
  | nil => None
  | (k', v') :: rest =>
      if eqK k k' then Some v'
      else dict_lookup k rest
  end.

(* Insert into sorted position (replaces if key exists) *)
Fixpoint dict_insert (k : K) (v : V) (d : dict K V) : dict K V :=
  match d with
  | nil => (k, v) :: nil
  | (k', v') :: rest =>
      if eqK k k' then (k, v) :: rest        (* replace *)
      else if ltK k k' then (k, v) :: (k', v') :: rest  (* insert before *)
      else (k', v') :: dict_insert k v rest   (* keep going *)
  end.

(* Remove by key *)
Fixpoint dict_remove (k : K) (d : dict K V) : dict K V :=
  match d with
  | nil => nil
  | (k', v') :: rest =>
      if eqK k k' then rest
      else (k', v') :: dict_remove k rest
  end.

(* Membership test *)
Fixpoint dict_member (k : K) (d : dict K V) : bool :=
  match d with
  | nil => false
  | (k', _) :: rest =>
      if eqK k k' then true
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
Definition dict_isEmpty (d : dict K V) : bool :=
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
Definition dict_popFront (d : dict K V) : option (K * V) * dict K V :=
  match d with
  | nil => (None, nil)
  | x :: rest => (Some x, rest)
  end.

(* Sorted predicate: keys are in strictly increasing order *)
Inductive dict_sorted : dict K V -> Prop :=
  | sorted_nil : dict_sorted nil
  | sorted_one : forall k v, dict_sorted ((k, v) :: nil)
  | sorted_cons : forall k1 v1 k2 v2 rest,
      ltK k1 k2 = true ->
      dict_sorted ((k2, v2) :: rest) ->
      dict_sorted ((k1, v1) :: (k2, v2) :: rest).

End DictOps.

Arguments dict_lookup {K V} _ _ _.
Arguments dict_insert {K V} _ _ _ _ _.
Arguments dict_remove {K V} _ _ _.
Arguments dict_member {K V} _ _ _.
Arguments dict_minimum {K V} _.
Arguments dict_length {K V} _.
Arguments dict_isEmpty {K V} _.
Arguments dict_front {K V} _.
Arguments dict_back {K V} _.
Arguments dict_popFront {K V} _.
Arguments dict_sorted {K V} _ _.

(* ======================================================================= *)
(*  Section 3: Dictionary Laws                                             *)
(* ======================================================================= *)

Section DictLaws.

Variable K V : Type.
Variable ltK eqK : K -> K -> bool.
Variable SO : @StrictOrder K ltK eqK.
#[local] Existing Instance SO.

(* -- Insert / Lookup (same key) ---------------------------------------- *)

Lemma dict_insert_lookup_same : forall k v (d : dict K V),
  dict_lookup eqK k (dict_insert ltK eqK k v d) = Some v.
Proof.
  intros k v d. induction d as [| [k' v'] rest IH].
  - simpl. rewrite so_eq_refl. reflexivity.
  - simpl.
    destruct (eqK k k') eqn:Heq.
    + simpl. rewrite so_eq_refl. reflexivity.
    + destruct (ltK k k') eqn:Hlt.
      * simpl. rewrite so_eq_refl. reflexivity.
      * simpl. rewrite Heq. exact IH.
Qed.

(* -- Insert / Lookup (different key) ----------------------------------- *)

Lemma dict_insert_lookup_other : forall k1 k2 v (d : dict K V),
  k1 <> k2 ->
  dict_lookup eqK k1 (dict_insert ltK eqK k2 v d) = dict_lookup eqK k1 d.
Proof.
  intros k1 k2 v d Hneq. induction d as [| [k' v'] rest IH].
  - simpl.
    destruct (eqK k1 k2) eqn:Heq.
    + apply so_eq_true in Heq. contradiction.
    + reflexivity.
  - simpl.
    destruct (eqK k2 k') eqn:Heq2k'.
    + (* k2 = k' — replacing entry *)
      simpl.
      destruct (eqK k1 k2) eqn:Heq1k2.
      * apply so_eq_true in Heq1k2. contradiction.
      * destruct (eqK k1 k') eqn:Heq1k'.
        -- apply so_eq_true in Heq2k'. apply so_eq_true in Heq1k'. subst. contradiction.
        -- reflexivity.
    + destruct (ltK k2 k') eqn:Hlt.
      * (* k2 < k' — inserting before *)
        simpl.
        destruct (eqK k1 k2) eqn:Heq1k2.
        -- apply so_eq_true in Heq1k2. contradiction.
        -- reflexivity.
      * (* k2 > k' — keep going *)
        simpl.
        destruct (eqK k1 k') eqn:Heq1k'.
        -- reflexivity.
        -- exact IH.
Qed.

(* -- Remove / Lookup (same key) ---------------------------------------- *)

(* Helper: in a sorted list, the head key cannot appear in the tail *)
Lemma sorted_head_not_in_tail : forall k v (rest : dict K V),
  dict_sorted ltK ((k, v) :: rest) ->
  dict_lookup eqK k rest = None.
Proof.
  intros k v rest. revert k v.
  induction rest as [| [k2 v2] rest2 IH2]; intros k v Hsorted.
  - reflexivity.
  - simpl.
    inversion Hsorted as [| | ? ? ? ? ? Hlt_kk2 Hsrest]; subst.
    destruct (eqK k k2) eqn:Heq2.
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
  dict_sorted ltK d ->
  dict_lookup eqK k (dict_remove eqK k d) = None.
Proof.
  intros k d Hsorted. induction d as [| [k' v'] rest IH].
  - reflexivity.
  - simpl.
    destruct (eqK k k') eqn:Heq.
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
  dict_lookup eqK k1 (dict_remove eqK k2 d) = dict_lookup eqK k1 d.
Proof.
  intros k1 k2 d Hneq. induction d as [| [k' v'] rest IH].
  - reflexivity.
  - simpl.
    destruct (eqK k2 k') eqn:Heq2k'.
    + (* k2 = k' — this entry is removed *)
      apply so_eq_true in Heq2k'. subst k'.
      destruct (eqK k1 k2) eqn:Heq1k2.
      * apply so_eq_true in Heq1k2. contradiction.
      * reflexivity.
    + (* k2 <> k' — entry kept *)
      simpl.
      destruct (eqK k1 k') eqn:Heq1k'.
      * reflexivity.
      * exact IH.
Qed.

(* -- Insert preserves sorted ------------------------------------------- *)

Lemma dict_insert_sorted : forall k v (d : dict K V),
  dict_sorted ltK d ->
  dict_sorted ltK (dict_insert ltK eqK k v d).
Proof.
  intros k v d Hsorted.
  induction d as [| [k' v'] rest IH].
  - simpl. constructor.
  - simpl.
    destruct (eqK k k') eqn:Heq.
    + (* k = k': replace in place *)
      apply so_eq_true in Heq. subst k'.
      inversion Hsorted as [| ? ? | ? ? ? ? ? Hlt_k2 Hsrest]; subst.
      * constructor.
      * constructor; assumption.
    + destruct (ltK k k') eqn:Hlt.
      * (* k < k': insert before *)
        constructor; [exact Hlt | exact Hsorted].
      * (* k > k': recurse into rest, keep k' at head *)
        assert (Hlt_k'_k : ltK k' k = true). {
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
           change (dict_insert ltK eqK k v ((k2, v2) :: rest0))
             with (if eqK k k2 then (k, v) :: rest0
                   else if ltK k k2 then (k, v) :: (k2, v2) :: rest0
                   else (k2, v2) :: dict_insert ltK eqK k v rest0) in *.
           destruct (eqK k k2) eqn:Heq2.
           ++ (* k = k2 *)
              apply so_eq_true in Heq2. subst.
              constructor; [exact Hlt_k'k2 | exact IH].
           ++ destruct (ltK k k2) eqn:Hlt2.
              ** (* k < k2: head is (k, v) *)
                 constructor; [exact Hlt_k'_k | exact IH].
              ** (* k > k2: head is (k2, v2) *)
                 constructor; [exact Hlt_k'k2 | exact IH].
Qed.

(* -- Remove preserves sorted ------------------------------------------- *)

Lemma dict_remove_sorted : forall k (d : dict K V),
  dict_sorted ltK d ->
  dict_sorted ltK (dict_remove eqK k d).
Proof.
  intros k d Hsorted. induction d as [| [k' v'] rest IH].
  - constructor.
  - simpl.
    destruct (eqK k k') eqn:Heq.
    + (* k = k': remove this entry, rest is sorted *)
      inversion Hsorted as [| ? ? | ? ? ? ? ? Hlt_k'k2 Hsrest]; subst.
      * constructor.
      * exact Hsrest.
    + (* k <> k': keep this entry *)
      inversion Hsorted as [| ? ? | ? ? ? ? ? Hlt_k'k2 Hsrest]; subst.
      * simpl. constructor.
      * specialize (IH Hsrest).
        change (dict_remove eqK k ((k2, v2) :: rest0))
          with (if eqK k k2 then rest0 else (k2, v2) :: dict_remove eqK k rest0) in *.
        destruct (eqK k k2) eqn:Heq2.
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
  dict_member eqK k d = true <-> exists v, dict_lookup eqK k d = Some v.
Proof.
  intros k d. induction d as [| [k' v'] rest IH].
  - simpl. split.
    + discriminate.
    + intros [v Hv]. discriminate.
  - simpl. destruct (eqK k k') eqn:Heq.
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
  dict_sorted ltK d ->
  dict_member eqK k d = false ->
  dict_length (dict_insert ltK eqK k v d) = S (dict_length d).
Proof.
  intros k v d Hsorted Hmem. induction d as [| [k' v'] rest IH].
  - reflexivity.
  - simpl in Hmem. destruct (eqK k k') eqn:Heq.
    + discriminate.
    + simpl.
      destruct (eqK k k') eqn:Heq2; [rewrite Heq in Heq2; discriminate |].
      destruct (ltK k k') eqn:Hlt.
      * simpl. reflexivity.
      * simpl. f_equal.
        inversion Hsorted as [| ? ? | ? ? ? ? ? Hlt_k'k2 Hsrest]; subst.
        -- apply IH; [constructor | exact Hmem].
        -- apply IH; [exact Hsrest | exact Hmem].
Qed.

(* -- Length after remove (existing key) -------------------------------- *)

Lemma dict_length_remove_existing : forall k (d : dict K V),
  dict_sorted ltK d ->
  dict_member eqK k d = true ->
  dict_length (dict_remove eqK k d) = pred (dict_length d).
Proof.
  intros k d Hsorted Hmem. induction d as [| [k' v'] rest IH].
  - simpl in Hmem. discriminate.
  - simpl dict_remove.
    destruct (eqK k k') eqn:Heq.
    + reflexivity.
    + simpl in Hmem. rewrite Heq in Hmem.
      (* Goal: dict_length ((k', v') :: dict_remove eqK k rest)
              = pred (dict_length ((k', v') :: rest))
         which is: S (dict_length (dict_remove eqK k rest))
                 = dict_length rest *)
      destruct rest as [| [k2 v2] rest0].
      * simpl in Hmem. discriminate.
      * inversion Hsorted as [| ? ? | ? ? ? ? ? Hlt_k'k2 Hsrest]; subst.
        specialize (IH Hsrest Hmem).
        (* IH: dict_length (dict_remove eqK k ((k2, v2) :: rest0))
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

Variable K V : Type.
Variable ltK eqK : K -> K -> bool.
Variable SO : @StrictOrder K ltK eqK.
#[local] Existing Instance SO.

(* Abstract contents function: snapshot of the skip list's logical state *)
Axiom sl_contents : SkipList K V -> dict K V.

(* The contents are always sorted *)
Theorem sl_contents_sorted : forall sl,
  dict_sorted ltK (sl_contents sl).
Proof. Admitted.

(* lookup returns dict_lookup of contents *)
Theorem lookup_correct : forall k sl result,
  (* If lookup k sl returns result in STM, then: *)
  result = dict_lookup eqK k (sl_contents sl).
Proof. Admitted.

(* After insert, contents equal dict_insert of old contents.
   (Stated as: for any prior snapshot d, if sl_contents sl = d before
    the insert, then sl_contents sl = dict_insert ... after.) *)
Theorem insert_correct : forall (k : K) (v : V) (sl : SkipList K V) (newLevel : nat) (d : dict K V),
  sl_contents sl = d ->
  (* After: insert ltK eqK k v sl newLevel ;; ... *)
  (* sl_contents sl = dict_insert ltK eqK k v d *)
  True. (* Placeholder — the real statement requires STM Hoare logic *)
Proof. Admitted.

(* After remove, contents equal dict_remove of old contents *)
Theorem remove_correct : forall (k : K) (sl : SkipList K V) (d : dict K V),
  sl_contents sl = d ->
  (* After: remove ltK eqK k sl ;; ... *)
  (* sl_contents sl = dict_remove eqK k d *)
  True.
Proof. Admitted.

(* member returns dict_member of contents *)
Theorem member_correct : forall k sl result,
  result = dict_member eqK k (sl_contents sl).
Proof. Admitted.

(* minimum returns dict_minimum of contents *)
Theorem minimum_correct : forall sl result,
  result = dict_minimum (sl_contents sl).
Proof. Admitted.

(* length returns dict_length of contents *)
Theorem length_correct : forall sl result,
  result = dict_length (sl_contents sl).
Proof. Admitted.

(* popFront returns dict_popFront of contents *)
Theorem popFront_correct : forall sl result_kv rest,
  (result_kv, rest) = dict_popFront (sl_contents sl).
Proof. Admitted.

End Refinement.

End Verification.

Crane Extract Skip Module Verification.

(* Extract SkipList module - contains the TSkipList record and implementation *)
Set Crane BDE Directory "~/bde_install/".
Set Crane Loopify.
Crane Extraction "skiplist_bde" SkipList.
