From Crane.Monads Require Import ITree Error Indices Store
  STM.Atomic STM.TransactionDefs STM.ForkDefs STM.WriteLog.
From Crane.Utils Require Import HMap HAList.

From Stdlib Require Import List Classes.EquivDec.

Import ListNotations.

From ExtLib Require Import Structures.Reducible.

From ITree Require Import Basics.Basics Basics.CategoryOps Events.Exception Events.State.

Import Basics.Monads.

From Crane Require Monads.STM.

(** Implements transactions by executing them atomically (blocks all other
    threads from executing until it is finished), against a write log (any
    [HMap] [M]). *)
Definition handle_atomic_transactions {T} `{STM.TVarClass T} {V : T -> Type}
  {M} `{HMap (@idx_key T T) (idx_key_type V) M} `{Foldable M (sigT (@idx_key_type T T V))} :
  transactionE (STM.stmE T V) ~> atomicE (STM.Event T V) :=
  fun _ e =>
    match e with
    | Transaction t =>
        Atomic ('(m, o) <- run_write_log t HMap.empty ;;
                match o with
                | STM.Done a =>
                    commit_log m ;;
                    Ret (Some a)
                | _ => Ret None
                end)
    end.

(** [handle_atomic_transactions] as an [atomicE] event. *)
Definition atomic_transactions {T} `{STM.TVarClass T} {V : T -> Type}
  {M} `{HMap (@idx_key T T) (idx_key_type V) M} `{Foldable M (sigT (@idx_key_type T T V))}
  {E} `{atomicE (STM.Event T V) -< E} : transactionE (STM.stmE T V) ~> itree E :=
  fun _ e => trigger (handle_atomic_transactions (M := M) _ e).

(** Run a forking program of transactions, each as one atomic step,
    round-robin, returning the final store. *)
Definition run_atomic_transactions {T} {ltu : T -> T -> Prop} `{Ix_Correct T ltu} `{STM.TVarClass T}
  {V : T -> Type}
  (t1 : itree (transactionE (STM.stmE T V) +' forkE) unit) :
  itree (exceptE Err) (halist (@idx_key T T) (idx_key_type V) * unit) :=
  let t2 := interp (case_ (C := IFun) (bif := sum1)
                          (c := itree (forkE +' atomicE (STM.Event T V) +' STM.Event T V))
                          (atomic_transactions (M := halist (@idx_key T T) (idx_key_type V)))
                          (fun _ e => trigger e))
                   t1 in
  let t3 : itree (STM.Event T V) unit := run_atomic (schedule_rr [t2]) in
  let t4 : stateT _ (itree (exceptE Err)) _ :=
    interp_state (fun _ e => STM.handle ltu e) t3 in
  t4 HMap.empty.
