(** Transactions as subcomputations that can potentially fail. *)

From Crane Require Import Monads.STM.UniverseDefs Monads.ITree.

From ITree Require Import Basics.Basics Basics.CategoryOps.

(** Run a transaction once: [Some] of its result if it committed, [None]
    if it aborted. *)
Variant transactionE E : Type -> Type :=
| Transaction : forall {A}, itree E A -> transactionE E (option A).

Arguments Transaction {E} {A} (_).

(** Handle [Atomically t] by running [t] as a [Transaction] until it
    commits. *)
Definition h_atomically {K} {V : K -> Type} {E} `{transactionE (stmE V) -< E} : runStmE V ~> itree E :=
  fun _ e =>
    match e with
    | Atomically t =>
        ITree.iter (fun _ =>
                      oa <- trigger (Transaction t) ;;
                      match oa with
                      | None => Ret (inl tt)
                      | Some a => Ret (inr a)
                      end) tt
    end.


(** Turn every [atomically] of a program into retried [Transaction]s. *)
Definition run_atomically {K} {V : K -> Type} {E A} (t0 : itree (runStmE V +' E) A):
  itree (transactionE (stmE V) +' E) A :=
  interp (bimap h_atomically (id_ _)) t0.
