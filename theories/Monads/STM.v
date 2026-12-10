(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Software transactional memory, after Haskell's
    [Control.Concurrent.STM]: transactional variables (TVars) and
    transactions over them, in the [itree] of a program run by [run].

    A program is written against an abstract [TVars], the type of TVars
    and nothing more, and [run] takes it polymorphic in them:
    [forall R : TVars, itree (runStmE R V +' E) A], as [ST.run] takes a
    program polymorphic in its [ST.Refs].  Inside the program a TVar is of
    an abstract type, so the program cannot look into one, forge one, or
    return one from the run; only the model, [model_tvars], knows that a
    TVar is a location.  Values of different types share the TVars through
    [ST]'s codes: a TVar holding [A] is a cell at the code a [ST.Code V A]
    instance gives [A], so no operation takes a code argument.

    A transaction is an [itree (stmE R V)]: it makes, reads and writes
    TVars ([tvarE]), and abandons itself ([retry]) or falls back to another
    transaction ([or_else]) ([controlE]).  [atomically] runs a transaction
    as one step of the program ([runStmE]).  [run] interprets a program,
    one transaction after another, over [ST]'s store ([ST.mem]); the
    models under [Monads/STM/] (write log, single global lock, atomic
    transactions, TL2) run transactions of several threads interleaved,
    and all of them give [Retry] and [OrElse] the meaning of
    [run_transaction].

    Extraction maps a TVar of every [TVars] to [stm::TVar<A>] of the C++
    runtime ([stm_adapter.h], the same spellings in both flavours) and
    each operation to its function there; the events, the class and the
    codes disappear. *)

From Stdlib Require Import
  PrimString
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
  Utils.HMap
.

From Crane Require Monads.ST.

Import Monads.
Local Open Scope monad_scope.

(** The type a program sees: TVars holding values of a type. *)
Class TVars : Type := {
  tvar : Type -> Type
}.

(** The TVar operations of a transaction, each naming the code [c] of the
    values it touches; programs use the code-free operations below. *)
Variant tvarE (R : TVars) (V : nat -> Type) : Type -> Type :=
| NewTVar (c : nat) (v : V c) : tvarE R V (@tvar R (V c))
| ReadTVar (c : nat) (x : @tvar R (V c)) : tvarE R V (V c)
| WriteTVar (c : nat) (x : @tvar R (V c)) (v : V c) : tvarE R V unit.

(** Transaction control: [Retry] abandons the transaction, to be rerun
    once a TVar it read changes; [OrElse t1 t2] runs [t1], and [t2] in its
    place if [t1] retries. *)
Inductive controlE (R : TVars) (V : nat -> Type) : Type -> Type :=
| Retry : controlE R V void
| OrElse {A : Type} (t1 t2 : itree (controlE R V +' tvarE R V) A) : controlE R V A.

(** The events of a transaction body. *)
Definition stmE (R : TVars) (V : nat -> Type) : Type -> Type := controlE R V +' tvarE R V.

(** Running transactions in a program: [Atomically t] runs [t] as one
    atomic step; [NewTVarIO c v] makes a TVar outside any transaction
    (Haskell's [newTVarIO]). *)
Variant runStmE (R : TVars) (V : nat -> Type) : Type -> Type :=
| Atomically {A : Type} (t : itree (stmE R V) A) : runStmE R V A
| NewTVarIO (c : nat) (v : V c) : runStmE R V (@tvar R (V c)).

Arguments Retry {R V}.
Arguments OrElse {R V A} t1 t2.
Arguments Atomically {R V A} t.

(** A transaction body performs TVar operations. *)
#[global] Instance tvar_in_stmE {R : TVars} {V : nat -> Type} : tvarE R V -< stmE R V :=
  fun _ e => inr1 e.

(** A transaction body performs transaction control. *)
#[global] Instance control_in_stmE {R : TVars} {V : nat -> Type} : controlE R V -< stmE R V :=
  fun _ e => inl1 e.

Section Operations.

  (** The operations work in any effect type [E] that includes their
      events. *)
  Context {R : TVars} {V : nat -> Type} {E : Type -> Type}.

  (** A fresh TVar holding [a].  Each operation stores [A] at
      [ST.code V A], casting through [ST.code_ok]. *)
  Definition new_tvar `{tvarE R V -< E} {A : Type} `{ST.Code V A} (a : A) : itree E (tvar A) :=
    match ST.code_ok V A in _ = X return X -> itree E (tvar X) with
    | eq_refl => fun a => trigger (NewTVar R V (ST.code V A) a)
    end a.

  (** The value of [x] in this transaction. *)
  Definition read_tvar `{tvarE R V -< E} {A : Type} `{ST.Code V A} (x : tvar A) : itree E A :=
    match ST.code_ok V A in _ = X return tvar X -> itree E X with
    | eq_refl => fun x => trigger (ReadTVar R V (ST.code V A) x)
    end x.

  (** Set [x] to [v] in this transaction. *)
  Definition write_tvar `{tvarE R V -< E} {A : Type} `{ST.Code V A} (x : tvar A) (v : A)
    : itree E unit :=
    match ST.code_ok V A in _ = X return tvar X -> X -> itree E unit with
    | eq_refl => fun x v => trigger (WriteTVar R V (ST.code V A) x v)
    end x v.

  (** Apply [f] to the value of [x] in place. *)
  Definition modify_tvar `{tvarE R V -< E} {A : Type} `{ST.Code V A} (x : tvar A) (f : A -> A)
    : itree E unit :=
    v <- read_tvar x ;;
    write_tvar x (f v).

  (** Abandon the transaction, to be rerun once a TVar it read changes. *)
  Definition retry `{controlE R V -< E} {A : Type} : itree E A :=
    trigger (@Retry R V) >>= fun x : void => match x with end.

  (** Run [t1], and [t2] in its place if [t1] retries; [t1]'s writes are
      then undone. *)
  Definition or_else `{controlE R V -< E} {A : Type} (t1 t2 : itree (stmE R V) A) : itree E A :=
    trigger (OrElse t1 t2).

  (** Proceed if [b] holds, else [retry]: a guard that waits for a
      condition. *)
  Definition check `{controlE R V -< E} (b : bool) : itree E unit :=
    if b then Ret tt else retry.

  Context `{runStmE R V -< E}.

  (** Run [t] as one atomic step of the program. *)
  Definition atomically {A : Type} (t : itree (stmE R V) A) : itree E A :=
    trigger (Atomically t).

  (** A fresh TVar holding [a], made outside any transaction. *)
  Definition new_tvar_io {A : Type} `{ST.Code V A} (a : A) : itree E (tvar A) :=
    match ST.code_ok V A in _ = X return X -> itree E (tvar X) with
    | eq_refl => fun a => trigger (NewTVarIO R V (ST.code V A) a)
    end a.

End Operations.

(** Running one transaction against a state [S] that a model keeps for it
    (a write log, a read set, the store itself): the meaning of [Retry]
    and [OrElse] that every model shares. *)
Section Transaction.

  Context {R : TVars} {V : nat -> Type}.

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
  Context (handle_tvar : forall X, tvarE R V X -> S -> itree E (option (S * X))).

  (** The state [t2] of an [OrElse t1 t2] starts from, given the state
      before [t1] and the state [t1] retried in: [t1]'s writes are undone,
      but a model may keep what [t1] read. *)
  Context (rollback : S -> S -> S).

  (** A nested transaction run, for the branches of [OrElse]. *)
  Variant callE : Type -> Type :=
  | Call {A : Type} (t : itree (stmE R V) A) (s : S) : callE (S * outcome A).

  (** The outcome [o] at another result type, where it has no value. *)
  Definition no_value {A B : Type} (o : outcome A) : outcome B :=
    match o with
    | Done _ | Retried => Retried
    | Aborted => Aborted
    end.

  (** One run of [t] from [s], each [OrElse] branch a nested [Call]. *)
  Definition step_transaction {A : Type} (t : itree (stmE R V) A) (s : S)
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
          match c in controlE _ _ X return (X -> itree (stmE R V) A) -> _ with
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
  Definition run_transaction {A : Type} (t : itree (stmE R V) A) (s : S)
    : itree E (S * outcome A) :=
    mrec (fun _ c =>
            match c in callE X return itree (callE +' E) X with
            | Call t s => step_transaction t s
            end) (Call t s).

End Transaction.

Arguments Done {A} a.
Arguments Retried {A}.
Arguments Aborted {A}.

(** * The model *)

(** A TVar is a location of [ST]'s store. *)
Definition model_tvars : TVars := {| tvar := fun _ => nat |}.

(** The reference model: TVars as cells of [ST]'s store ([ST.mem]), each
    transaction run alone against it. *)
Section Model.

  Context {V : nat -> Type}.

  (** One TVar operation against the store: a new TVar takes the location
      [ST.fresh]; [None] where a read finds no cell. *)
  Definition step_tvar {X : Type} (e : tvarE model_tvars V X) (m : ST.mem V)
    : option (ST.mem V * X) :=
    match e in tvarE _ _ X return option (ST.mem V * X) with
    | NewTVar _ _ c v => let l := ST.fresh m in Some (add (l, c) v m, l)
    | ReadTVar _ _ c l =>
        match lookup (l, c) m with
        | Some v => Some (m, v)
        | None => None
        end
    | WriteTVar _ _ c l v => Some (add (l, c) v m, tt)
    end.

  Context {E : Type -> Type} `{exceptE Err -< E}.

  (** [step_tvar] as a handler: a read of a missing cell fails with [Err]. *)
  Definition handle : tvarE model_tvars V ~> Monads.stateT (ST.mem V) (itree E) :=
    fun _ e m =>
      match step_tvar e m with
      | Some p => Ret p
      | None => failwith "STM: no such TVar"
      end.

  (** A transaction run against the store itself: no log, a retried branch
      leaves the store as it found it. *)
  Definition run_alone {A : Type} (t : itree (stmE model_tvars V) A) (m : ST.mem V)
    : itree E (ST.mem V * outcome A) :=
    run_transaction (fun _ e m => Ret (step_tvar e m)) (fun s _ => s) t m.

  (** The model of [runStmE]: [atomically t] runs [t] alone and commits it;
      with no other thread to change what it read, a retry can never
      succeed and fails with [Err]. *)
  Definition handle_run : runStmE model_tvars V ~> Monads.stateT (ST.mem V) (itree E) :=
    fun _ e m =>
      match e with
      | Atomically t =>
          '(m', o) <- run_alone t m ;;
          match o with
          | Done a => Ret (m', a)
          | Retried => failwith "STM.atomically: retry with no other thread"
          | Aborted => failwith "STM: no such TVar"
          end
      | NewTVarIO _ _ c v => let l := ST.fresh m in Ret (add (l, c) v m, l)
      end.

  (** A whole program as a store transformer: its [atomically]s run in
      turn, its other events passed through. *)
  Definition interp : itree (runStmE model_tvars V +' E) ~> Monads.stateT (ST.mem V) (itree E) :=
    interp_state (case_ handle_run pure_state).

End Model.

(** A program polymorphic in its TVars, run from the empty store, one
    transaction after another. *)
Definition run {V : nat -> Type} {E : Type -> Type} `{exceptE Err -< E} {A : Type}
  (f : forall R : TVars, itree (runStmE R V +' E) A) : itree E A :=
  ITree.map snd (interp _ (f model_tvars) (@empty _ _ _ (ST.hmap V))).

(** * Extraction *)

From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Stdlib Require List.
Import List.ListNotations Crane.Cpp.

(** The TVars the extracted program is written against: their type is
    mapped below, whatever [TVars] it comes from. *)
Axiom cpp_tvars : TVars.

(** Runs a program in C++: its transactions happen where they are written,
    so what is left is the program with its other effects. *)
Axiom run_cpp : forall {V : nat -> Type} {E : Type -> Type} {A : Type},
  itree (runStmE cpp_tvars V +' E) A -> itree E A.

Crane Extract Skip tvarE.
Crane Extract Skip controlE.
Crane Extract Skip runStmE.
Crane Extract Skip stmE.
Crane Extract Skip tvar_in_stmE.
Crane Extract Skip control_in_stmE.

(** [run_cpp t] is just [t], whose other effects run as it does. *)
#[global] Instance run_cpp_mapping : OperationMapping (Ref (@run_cpp)) :=
  pass_through [] "t" [].
(** [TVars] holds only a type, so it is a one-constructor enum in C++. *)
#[global] Instance cpp_tvars_mapping : OperationMapping (Ref cpp_tvars) :=
  pure [] [] (Verbatim "TVars::BUILD_TVARS").

(** The [TVars] a program is written against is a C++ value with nothing
    in it: the operations take no such argument. *)
Crane Extraction Implicit new_tvar [R].
Crane Extraction Implicit read_tvar [R].
Crane Extraction Implicit write_tvar [R].
Crane Extraction Implicit modify_tvar [R].
Crane Extraction Implicit retry [R].
Crane Extraction Implicit or_else [R].
Crane Extraction Implicit check [R].
Crane Extraction Implicit atomically [R].
Crane Extraction Implicit new_tvar_io [R].

(** A TVar is [stm::TVar<A>], a reference-counted handle: copies share one
    variable. *)
#[global] Instance tvar_mapping (R : TVars) (A : Type) : TypeMapping (@tvar R A) :=
  {| type_headers := ["stm_adapter.h"%pstring];
     type_cpp := Apply "stm::TVar" [TypeArg (StoredComponent "contents")];
     type_components :=
       [{| component_name := "contents"; component_type := KnownType A |}];
     type_copy := UnknownCopy;
     type_access := ReadOnlyValue ReadByConstReference;
     type_views := NoViews (@tvar R A);
     type_interface := AbstractInterface;
     type_model := Structural;
     type_lifetime := NativeRAII;
     type_release := OrdinaryRelease;
     type_numerals := None |}%pstring.

(** [new_tvar] is [stm::newTVar] at the TVar's value type, which a
    lambda's own closure type is not, taking ownership of the value. *)
#[global] Instance new_tvar_mapping : OperationMapping (Ref (@new_tvar)) :=
  effect_args ["stm_adapter.h"%pstring] (uses Take ["a"%pstring])
    (Structured (Call "stm::newTVar" [StoredComponent "contents"] [Arg "a"]))%pstring.

(** [new_tvar_io] is [stm::newTVar] too: a TVar needs no transaction to be
    made. *)
#[global] Instance new_tvar_io_mapping : OperationMapping (Ref (@new_tvar_io)) :=
  effect_args ["stm_adapter.h"%pstring] (uses Take ["a"%pstring])
    (Structured (Call "stm::newTVar" [StoredComponent "contents"] [Arg "a"]))%pstring.

(** [read_tvar] is [stm::readTVar] on the current transaction. *)
#[global] Instance read_tvar_mapping : OperationMapping (Ref (@read_tvar)) :=
  effect_cpp ["stm_adapter.h"%pstring] ["x"%pstring]
    (Structured (Call "stm::readTVar" [] [Arg "x"]))%pstring.

(** [write_tvar] is [stm::writeTVar], taking ownership of the new value. *)
#[global] Instance write_tvar_mapping : OperationMapping (Ref (@write_tvar)) :=
  effect_args ["stm_adapter.h"%pstring] (uses ReadCanonical ["x"%pstring] ++ uses Take ["v"%pstring])
    (Structured (Call "stm::writeTVar" [] [Arg "x"; Arg "v"]))%pstring.

(** [retry] is [stm::retry] at the expected result type; it throws to the
    enclosing [atomically]. *)
#[global] Instance retry_mapping : OperationMapping (Ref (@retry)) :=
  effect_cpp ["stm_adapter.h"%pstring] []
    (Structured (Call "stm::retry" [TypeParameter "A"] []))%pstring.

(** [or_else] is [stm::orElse].  C++ evaluates both branches before the
    call, so a [retry] in [t1] retries the whole transaction rather than
    falling back to [t2]. *)
#[global] Instance or_else_mapping : OperationMapping (Ref (@or_else)) :=
  effect_cpp ["stm_adapter.h"%pstring] ["t1"%pstring; "t2"%pstring]
    (Structured (Call "stm::orElse" [TypeParameter "A"] [Arg "t1"; Arg "t2"]))%pstring.

(** [atomically] is [stm::atomically] over a nullary lambda; the adapter
    keeps the transaction in a thread-local, so reads and writes take none. *)
#[global] Instance atomically_mapping : OperationMapping (Ref (@atomically)) :=
  effect_cpp ["stm_adapter.h"%pstring] ["t"%pstring]
    (Expr "stm::atomically([&] { return %arg(t); })")%pstring.
