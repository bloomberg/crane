(** Transactions as subcomputations that can potentially fail. *)

From Crane Require Import Monads.ITree.
From Crane Require Monads.STM.

From ITree Require Import Basics.Basics Basics.CategoryOps.

(** Run a transaction once: [Some] of its result if it committed, [None]
    if it aborted or retried. *)
Variant transactionE E : Type -> Type :=
| Transaction : forall {A}, itree E A -> transactionE E (option A).

Arguments Transaction {E} {A} (_).

(** Run [t] as [Transaction]s until one commits. *)
Definition commit_loop {E F} `{transactionE E -< F} {A} (t : itree E A) : itree F A :=
  ITree.iter (fun _ =>
                oa <- trigger (Transaction t) ;;
                match oa with
                | None => Ret (inl tt)
                | Some a => Ret (inr a)
                end) tt.

(** Handle [Atomically t] by running [t] as a [Transaction] until it
    commits; [NewTVarIO idx v] is the transaction [new_tvar idx v]. *)
Definition handle_atomically {T} `{STM.TVarClass T} {V : T -> Type} {E}
  `{transactionE (STM.stmE T V) -< E} : STM.runStmE T V ~> itree E :=
  fun _ e =>
    match e with
    | STM.Atomically t => commit_loop t
    | STM.NewTVarIO _ _ idx v => commit_loop (STM.new_tvar idx v)
    end.

(** Turn every [atomically] of a program into retried [Transaction]s. *)
Definition run_atomically {T} `{STM.TVarClass T} {V : T -> Type} {E A}
  (t0 : itree (STM.runStmE T V +' E) A) : itree (transactionE (STM.stmE T V) +' E) A :=
  interp (bimap handle_atomically (id_ _)) t0.

(** Pass an event through unchanged. *)
Definition handle_trigger {E F} `{E -< F} : Handler E F :=
  fun _ e => trigger e.
