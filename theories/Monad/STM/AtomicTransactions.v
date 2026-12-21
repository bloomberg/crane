From Crane Require Import Monad.ITree Monad.Error Monad.STM.Atomic Monad.STM.TransactionDefs Monad.STM.ForkDefs Monad.STM.WriteLog.
From Crane Require Import Utils.HMap Utils.HAList.

From Stdlib Require Import List Classes.EquivDec.

Import ListNotations.

From ITree Require Import Basics.Basics Basics.CategoryOps Events.Exception Events.State.

Import Basics.Monads.

From Crane Require Monad.ST Monad.STM.

(** Implements transactions by executing them atomically (blocks all other
    threads from executing until it is finished), against a write log. *)
Definition handle_atomic_transactions {V : nat -> Type} :
  transactionE (STM.stmE STM.model_tvars V) ~> atomicE (STM.tvarE STM.model_tvars V) :=
  fun _ e =>
    match e with
    | Transaction t =>
        Atomic ('(m, o) <- run_write_log t (@HMap.empty _ _ _ (ST.hmap V)) ;;
                match o with
                | STM.Done a =>
                    commit_log m ;;
                    Ret (Some a)
                | _ => Ret None
                end)
    end.

(** [handle_atomic_transactions] as an [atomicE] event. *)
Definition atomic_transactions {V : nat -> Type}
  {E} `{atomicE (STM.tvarE STM.model_tvars V) -< E} :
  transactionE (STM.stmE STM.model_tvars V) ~> itree E :=
  fun _ e => trigger (handle_atomic_transactions _ e).

(** Run a forking program of transactions, each as one atomic step,
    round-robin, returning the final store. *)
Definition run_atomic_transactions {V : nat -> Type}
  (t1 : itree (transactionE (STM.stmE STM.model_tvars V) +' forkE) unit) :
  itree (exceptE Err) (ST.mem V * unit) :=
  let t2 := interp (case_ (C := IFun) (bif := sum1)
                          (c := itree (forkE +' atomicE (STM.tvarE STM.model_tvars V)
                                       +' STM.tvarE STM.model_tvars V))
                          atomic_transactions
                          (fun _ e => trigger e))
                   t1 in
  let t3 : itree (STM.tvarE STM.model_tvars V) unit := run_atomic (schedule_rr [t2]) in
  let t4 : stateT _ (itree (exceptE Err)) _ :=
    interp_state (fun _ e => STM.handle _ e) t3 in
  t4 (@HMap.empty _ _ _ (ST.hmap V)).
