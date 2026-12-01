(** Implements the single global lock STM algorithm. *)
From Crane Require Import Monads.ITree Monads.Error Monads.Indices Monads.Store
  Monads.STM.TransactionDefs Monads.STM.WriteLog Monads.STM.ForkDefs.
From Crane.Utils Require Import HMap HAList.

From Stdlib Require Import Arith.PeanoNat Bool.Bool Classes.EquivDec List.

Import ListNotations.

From ExtLib Require Import Structures.Reducible.

From ITree Require Import Basics.Basics Basics.CategoryOps Events.State Events.Exception.

Import Basics.Monads.

From Crane Require Monads.STM.

(** The one global lock: take it if free, or release it. *)
Variant lockE : Type -> Type :=
| TryLock : lockE bool
| Unlock : lockE unit.

(** Take the lock, trying until it is free. *)
Definition spinlock {E} `{lockE -< E} : itree E unit :=
  ITree.iter (fun n => b <- trigger TryLock ;; if (b : bool) then Ret (inr tt) else Ret (inl (S n))) 0.

(** Implements transactions through a single global lock that is acquired
    before transaction execution; writes go to a log (any [HMap] [M])
    committed at the end. *)
Definition single_global_lock {T} `{STM.TVarClass T} {V : T -> Type}
  {M} `{HMap (@idx_key T T) (idx_key_type V) M} `{Foldable M (sigT (@idx_key_type T T V))}
  {E} `{lockE -< E} `{STM.Event T V -< E} :
  transactionE (STM.stmE T V) ~> itree E :=
  fun _ e =>
    match e with
    | Transaction t =>
        spinlock ;;
        '(m, o) <- run_write_log t HMap.empty ;;
        match o with
        | STM.Done a =>
            commit_log m ;;
            trigger Unlock ;;
            Ret (Some a)
        | _ =>
            trigger Unlock ;;
            Ret None
        end
    end.

(** The lock as a [bool] state, [true] while held. *)
Definition handle_lock {E} : lockE ~> stateT bool (itree E) :=
  fun _ e l =>
    match e with
    | TryLock => Ret (true, negb l)
    | Unlock => Ret (false, tt)
    end.

(** Run a forking program of transactions under the single global lock,
    round-robin, returning the final store and lock state. *)
Definition run_single_lock {T} {ltu : T -> T -> Prop} `{Ix_Correct T ltu} `{STM.TVarClass T}
  {V : T -> Type}
  (t1 : itree (transactionE (STM.stmE T V) +' forkE) unit) :
  itree (exceptE Err) (halist (@idx_key T T) (idx_key_type V) * (bool * unit)) :=
  let t2 : itree (forkE +' lockE +' STM.Event T V) unit :=
    interp (case_ (single_global_lock (M := halist (@idx_key T T) (idx_key_type V)))
                  handle_trigger) t1 in
  let t3 := schedule_rr [t2] in
  let t4 : stateT bool (itree (STM.Event T V)) unit := interp (case_ handle_lock pure_state) t3 in
  let t5 : stateT _ (itree (exceptE Err)) _ :=
    interp_state (fun _ e => STM.handle ltu e) (t4 false) in
  t5 HMap.empty.
