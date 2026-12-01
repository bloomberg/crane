(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Software transactional memory, after Haskell's
    [Control.Concurrent.STM]: transactional variables (TVars) and
    transactions over them.

    A TVar lives as long as the program, as a [Monads.Global] reference
    does, and is built the same way (the universe pattern): a TVar made at
    index [idx] holds values of type [V idx] and sits at a location of type
    [T] ([TVarClass]), so a model keeps every TVar in one heterogeneous
    store ([Monads.Store]) and computes with it.  A transaction is an
    [itree (stmE V)]: it makes, reads and writes TVars ([Event]), and
    abandons itself ([retry]) or falls back to another transaction
    ([or_else]) ([Control]).  [atomically] runs a transaction as one step
    of the program ([runStmE]).  [run] interprets a program, one
    transaction after another, over the store; the models under
    [Monads/STM/] (write log, single global lock, atomic transactions,
    TL2) run transactions of several threads interleaved.

    Extraction maps a TVar to [stm::TVar<A>] of the C++ runtime
    ([stm_adapter.h], the same spellings in both flavours) and each
    operation to its function there; the events, the class and the
    indices disappear.  For extraction, give [V] as a notation or a section
    [Let], so that [V idx] reduces to the value type where Crane reads it. *)

From Stdlib Require Import
  Arith.PeanoNat
  Classes.EquivDec
  PrimString
.

From ExtLib Require Import
  Structures.Reducible
.

From ITree Require Import
  Basics.Basics
  Basics.CategoryOps
  Events.Exception
  Events.State
  ITree
.

From Crane Require Import
  Extraction
  Monads.Error
  Monads.ITree
  Monads.Indices
  Monads.Store
  Utils.HAList
  Utils.HMap
.

From Crane Require Monads.Global.

Import Monads.
Local Open Scope monad_scope.

(** How TVars are represented over a location type [T], as
    [Global.RefClass] represents references: the model builds a TVar from a
    location and reads the location back. *)
Class TVarClass (T : Type) : Type :=
  {
    tvar : forall A : Type, Type;
    make_tvar : forall A : Type, T -> tvar A;
    tvar_index : forall A : Type, tvar A -> T;
  }.

(** TVars located at natural numbers, as [Global.NatRef]s. *)
#[global] Instance nat_tvar_class : TVarClass nat :=
  {| tvar := Global.NatRef;
     make_tvar := Global.MkNatRef;
     tvar_index := Global.nat_ref_index |}.

Section EventDefine.

  Variable (T : Type).
  Context `{TVarClass T}.

  (** The TVar operations of a transaction: a TVar made at index [idx]
      holds values of type [V idx]. *)
  Variant Event (V : T -> Type) : Type -> Type :=
  | NewTVar (idx : T) (v : V idx) : Event V (tvar (V idx))
  | ReadTVar (idx : T) : tvar (V idx) -> Event V (V idx)
  | WriteTVar (idx : T) : tvar (V idx) -> V idx -> Event V unit.

  (** Transaction control: [Retry] abandons the transaction, to be rerun
      once a TVar it read changes; [OrElse t1 t2] runs [t1], and [t2] in
      its place if [t1] retries. *)
  Inductive Control (V : T -> Type) : Type -> Type :=
  | Retry : Control V void
  | OrElse {A : Type} (t1 t2 : itree (Control V +' Event V) A) : Control V A.

  (** The events of a transaction body. *)
  Definition stmE (V : T -> Type) : Type -> Type := Control V +' Event V.

  (** Running transactions in a program: [Atomically t] runs [t] as one
      atomic step; [NewTVarIO idx v] makes a TVar outside any transaction
      (Haskell's [newTVarIO]). *)
  Variant runStmE (V : T -> Type) : Type -> Type :=
  | Atomically {A : Type} (t : itree (stmE V) A) : runStmE V A
  | NewTVarIO (idx : T) (v : V idx) : runStmE V (tvar (V idx)).

End EventDefine.

(** A transaction body performs TVar operations. *)
#[global] Instance event_in_stmE {T} `{TVarClass T} {V : T -> Type} : Event T V -< stmE T V :=
  fun _ e => inr1 e.

(** A transaction body performs transaction control. *)
#[global] Instance control_in_stmE {T} `{TVarClass T} {V : T -> Type} : Control T V -< stmE T V :=
  fun _ e => inl1 e.

Arguments Retry {T _ V}.
Arguments OrElse {T _ V A} t1 t2.
Arguments Atomically {T _ V A} t.

Section Operations.

  Context {T : Type}.
  Context `{TVarClass T}.
  Context {V : T -> Type}.
  Context {E : Type -> Type}.

  (** A fresh TVar at index [idx] holding [v].  The index is explicit
      because it cannot be inferred from [v]'s type. *)
  Definition new_tvar `{Event T V -< E} (idx : T) (v : V idx) : itree E (tvar (V idx)) :=
    trigger (NewTVar T V idx v).

  (** The value of [x] in this transaction. *)
  Definition read_tvar `{Event T V -< E} {idx : T} (x : tvar (V idx)) : itree E (V idx) :=
    trigger (ReadTVar T V idx x).

  (** Set [x] to [v] in this transaction. *)
  Definition write_tvar `{Event T V -< E} {idx : T} (x : tvar (V idx)) (v : V idx) : itree E unit :=
    trigger (WriteTVar T V idx x v).

  (** Abandon the transaction, to be rerun once a TVar it read changes. *)
  Definition retry `{Control T V -< E} {A : Type} : itree E A :=
    trigger (@Retry T _ V) >>= fun x : void => match x with end.

  (** Run [t1], and [t2] in its place if [t1] retries; [t1]'s writes are
      then undone. *)
  Definition or_else `{Control T V -< E} {A : Type} (t1 t2 : itree (stmE T V) A) : itree E A :=
    trigger (OrElse t1 t2).

  (** Proceed if [b] holds, else [retry]: a guard that waits for a
      condition. *)
  Definition check `{Control T V -< E} (b : bool) : itree E unit :=
    if b then Ret tt else retry.

  (** Apply [f] to the value of [x] in place. *)
  Definition modify_tvar `{Event T V -< E} {idx : T} (x : tvar (V idx)) (f : V idx -> V idx)
    : itree E unit :=
    v <- read_tvar x ;;
    write_tvar x (f v).

  Context `{runStmE T V -< E}.

  (** Run [t] as one atomic step of the program. *)
  Definition atomically {A : Type} (t : itree (stmE T V) A) : itree E A :=
    trigger (Atomically t).

  (** A fresh TVar at index [idx] holding [v], made outside any
      transaction. *)
  Definition new_tvar_io (idx : T) (v : V idx) : itree E (tvar (V idx)) :=
    trigger (NewTVarIO T V idx v).

End Operations.

(** Running one transaction against a state [S] that a model keeps for it
    (a write log, a read set, the store itself): the meaning of [Retry]
    and [OrElse] that every model shares. *)
Section Transaction.

  Context {T : Type}.
  Context `{TVarClass T}.
  Context {V : T -> Type}.

  (** How a transaction run ends: with a value, by [retry], or aborted by
      the model (a read it cannot make consistent). *)
  Variant outcome (A : Type) : Type :=
  | Done (a : A)
  | Retried
  | Aborted.

  Arguments Done {A} a.
  Arguments Retried {A}.
  Arguments Aborted {A}.

  Context {S : Type} {E : Type -> Type}.

  (** A model's TVar operation against the state: [None] aborts. *)
  Context (handle_tvar : forall X, Event T V X -> S -> itree E (option (S * X))).

  (** The state [t2] of an [OrElse t1 t2] starts from, given the state
      before [t1] and the state [t1] retried in: [t1]'s writes are undone,
      but a model may keep what [t1] read. *)
  Context (rollback : S -> S -> S).

  (** A nested transaction run, for the branches of [OrElse]. *)
  Variant callE : Type -> Type :=
  | Call {A : Type} (t : itree (stmE T V) A) (s : S) : callE (S * outcome A).

  (** The outcome [o] at another result type, where it has no value. *)
  Definition no_value {A B : Type} (o : outcome A) : outcome B :=
    match o with
    | Done _ | Retried => Retried
    | Aborted => Aborted
    end.

  (** One run of [t] from [s], each [OrElse] branch a nested [Call]. *)
  Definition step_transaction {A : Type} (t : itree (stmE T V) A) (s : S)
    : itree (callE +' E) (S * outcome A) :=
    ITree.iter (fun '(t, s) =>
      match observe t with
      | RetF a => Ret (inr (s, Done a))
      | TauF t' => Ret (inl (t', s))
      | VisF (inr1 e) k =>
          r <- translate (@inr1 callE E) (handle_tvar _ e s) ;;
          match r with
          | Some (s', x) => Ret (inl (k x, s'))
          | None => Ret (inr (s, Aborted))
          end
      | VisF (inl1 c) k =>
          match c in Control _ _ X return (X -> itree (stmE T V) A) -> _ with
          | Retry => fun _ => Ret (inr (s, Retried))
          | OrElse t1 t2 => fun k =>
              '(s1, o1) <- trigger (inl1 (Call t1 s)) ;;
              match o1 with
              | Done x => Ret (inl (k x, s1))
              | Aborted => Ret (inr (s1, Aborted))
              | Retried =>
                  '(s2, o2) <- trigger (inl1 (Call t2 (rollback s s1))) ;;
                  match o2 with
                  | Done x => Ret (inl (k x, s2))
                  | o2 => Ret (inr (s2, no_value o2))
                  end
              end
          end k
      end) (t, s).

  (** Run [t] from [s]: the final state and how the run ended. *)
  Definition run_transaction {A : Type} (t : itree (stmE T V) A) (s : S)
    : itree E (S * outcome A) :=
    mrec (fun _ c =>
            match c in callE X return itree (callE +' E) X with
            | Call t s => step_transaction t s
            end) (Call t s).

End Transaction.

Arguments Done {A} a.
Arguments Retried {A}.
Arguments Aborted {A}.

(** The reference model: TVars as cells of a store, each transaction run
    alone against it. *)
Section Model.

  Context {T : Type}.
  Context (ltu : T -> T -> Prop).
  Context `{Ix_Correct T ltu}.
  Context `{TVarClass T}.
  Context {V : T -> Type}.
  Context {M : Type}.
  Context `{HMap (@idx_key T T) (idx_key_type V) M}.
  Context `{Foldable M (sigT (@idx_key_type T T V))}.

  (** One TVar operation against the store: a new TVar takes the location
      [fresh]; [None] where a read finds no cell. *)
  Definition step_tvar {X : Type} (e : Event T V X) (mem : M) : option (M * X) :=
    match e in Event _ _ X return option (M * X) with
    | NewTVar _ _ idx v =>
        let n := Store.fresh ltu mem in
        Some (write_cell n idx v mem, make_tvar (V idx) n)
    | ReadTVar _ _ idx x =>
        match read_cell (tvar_index (V idx) x) idx mem with
        | Some v => Some (mem, v)
        | None => None
        end
    | WriteTVar _ _ idx x v => Some (write_cell (tvar_index (V idx) x) idx v mem, tt)
    end.

  Context {E : Type -> Type}.
  Context `{exceptE Err -< E}.

  (** [step_tvar] as a handler: a read of a missing cell fails with [Err]. *)
  Definition handle {X : Type} (e : Event T V X) : Monads.stateT M (itree E) X :=
    fun mem =>
      match step_tvar e mem with
      | Some p => Ret p
      | None => failwith "STM: no such TVar"
      end.

  (** A transaction run against the store itself: no log, a retried branch
      leaves the store as it found it. *)
  Definition run_alone {A : Type} (t : itree (stmE T V) A) (mem : M)
    : itree E (M * outcome A) :=
    run_transaction (fun _ e mem => Ret (step_tvar e mem)) (fun s _ => s) t mem.

  (** The model of [runStmE]: [atomically t] runs [t] alone and commits it;
      with no other thread to change what it read, a retry can never
      succeed and fails with [Err]. *)
  Definition handle_run {X : Type} (e : runStmE T V X) : Monads.stateT M (itree E) X :=
    fun mem =>
      match e with
      | Atomically t =>
          '(mem', o) <- run_alone t mem ;;
          match o with
          | Done a => Ret (mem', a)
          | Retried => failwith "STM.atomically: retry with no other thread"
          | Aborted => failwith "STM: no such TVar"
          end
      | NewTVarIO _ _ idx v =>
          let n := Store.fresh ltu mem in
          Ret (write_cell n idx v mem, make_tvar (V idx) n)
      end.

  (** Interpret the [atomically]s of a tree into a state monad over the
      store, the other events passed through. *)
  Definition interp : itree (runStmE T V +' E) ~> Monads.stateT M (itree E) :=
    interp_state (case_ (@handle_run) pure_state).

End Model.

(** Run a program from the empty store, one transaction after another,
    returning the final store and the result. *)
Definition run {A : Type}
  {T : Type} {ltu : T -> T -> Prop}
  `{Ix_Correct T ltu}
  `{TVarClass T}
  {E : Type -> Type}
  {V : T -> Type} `{exceptE Err -< E}
  (t : itree (runStmE T V +' E) A)
  : itree E (halist (@idx_key T T) (idx_key_type V) * A) :=
  interp ltu _ t HMap.empty.

From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp.

Crane Extract Skip Event.
Crane Extract Skip Control.
Crane Extract Skip runStmE.
Crane Extract Skip stmE.
Crane Extract Skip event_in_stmE.
Crane Extract Skip control_in_stmE.
(** The class only types a program's TVars: no C++ is written for it, its
    instances or its model operations. *)
Crane Extract Skip TVarClass.
Crane Extract Skip nat_tvar_class.
Crane Extract Skip make_tvar.
Crane Extract Skip tvar_index.

(** The index only picks the value type: no operation takes a C++ argument
    for it. *)
Crane Extraction Implicit new_tvar [idx].
Crane Extraction Implicit read_tvar [idx].
Crane Extraction Implicit write_tvar [idx].
Crane Extraction Implicit modify_tvar [idx].
Crane Extraction Implicit new_tvar_io [idx].


(** A TVar is [stm::TVar<A>], a reference-counted handle: copies share one
    variable. *)
#[global] Instance tvar_mapping (T : Type) (H : TVarClass T) (A : Type)
  : TypeMapping (@tvar T H A) :=
  {| type_headers := ["stm_adapter.h"%pstring];
     type_cpp := Apply "stm::TVar" [TypeArg (StoredComponent "contents")];
     type_components :=
       [{| component_name := "contents"; component_type := KnownType A |}];
     type_copy := UnknownCopy;
     type_access := ReadOnlyValue ReadByConstReference;
     type_views := NoViews (@tvar T H A);
     type_interface := AbstractInterface;
     type_model := Structural;
     type_lifetime := NativeRAII;
     type_release := OrdinaryRelease;
     type_numerals := None |}%pstring.

(** [new_tvar] is [stm::newTVar] at the TVar's value type, which a
    lambda's own closure type is not, taking ownership of the value. *)
#[global] Instance new_tvar_mapping : OperationMapping (Ref (@new_tvar)) :=
  effect_args [] (uses Take ["v"%pstring])
    (Structured (Call "stm::newTVar" [StoredComponent "contents"] [Arg "v"]))%pstring.

(** [new_tvar_io] is [stm::newTVar] too: a TVar needs no transaction to be
    made. *)
#[global] Instance new_tvar_io_mapping : OperationMapping (Ref (@new_tvar_io)) :=
  effect_args [] (uses Take ["v"%pstring])
    (Structured (Call "stm::newTVar" [StoredComponent "contents"] [Arg "v"]))%pstring.

(** [read_tvar] is [stm::readTVar] on the current transaction. *)
#[global] Instance read_tvar_mapping : OperationMapping (Ref (@read_tvar)) :=
  effect_cpp [] ["x"%pstring]
    (Structured (Call "stm::readTVar" [] [Arg "x"]))%pstring.

(** [write_tvar] is [stm::writeTVar], taking ownership of the new value. *)
#[global] Instance write_tvar_mapping : OperationMapping (Ref (@write_tvar)) :=
  effect_args [] (uses ReadCanonical ["x"%pstring] ++ uses Take ["v"%pstring])
    (Structured (Call "stm::writeTVar" [] [Arg "x"; Arg "v"]))%pstring.

(** [retry] is [stm::retry] at the expected result type; it throws to the
    enclosing [atomically]. *)
#[global] Instance retry_mapping : OperationMapping (Ref (@retry)) :=
  effect_cpp [] []
    (Structured (Call "stm::retry" [TypeParameter "A"] []))%pstring.

(** [or_else] is [stm::orElse].  C++ evaluates both branches before the
    call, so a [retry] in [t1] retries the whole transaction rather than
    falling back to [t2]. *)
#[global] Instance or_else_mapping : OperationMapping (Ref (@or_else)) :=
  effect_cpp [] ["t1"%pstring; "t2"%pstring]
    (Structured (Call "stm::orElse" [TypeParameter "A"] [Arg "t1"; Arg "t2"]))%pstring.

(** [atomically] is [stm::atomically] over a nullary lambda; the adapter
    keeps the transaction in a thread-local, so reads and writes take none. *)
#[global] Instance atomically_mapping : OperationMapping (Ref (@atomically)) :=
  effect_cpp [] ["t"%pstring]
    (Expr "stm::atomically([&] { return %arg(t); })")%pstring.
