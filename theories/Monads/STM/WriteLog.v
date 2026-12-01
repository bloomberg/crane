(** Write logs: a transaction's writes kept aside in a store of the shape
    of [ST]'s ([ST.mem]), and committed at the end. *)

From Crane Require Import Monads.ITree Utils.HAList Utils.HMap.
From Crane Require Monads.ST Monads.STM.

From ITree Require Import Basics.Basics.

Section WriteLog.

  Context {V : nat -> Type}.
  Context {E : Type -> Type} `{HE : STM.tvarE STM.model_tvars V -< E}.

  (** Write every entry of the log [m] to its TVar. *)
  Definition commit_log (m : ST.mem V) : itree E unit :=
    fold_halist (nat * nat) (ST.key_type V)
      (fun k v acc =>
         Vis (subevent (H := HE) _ (STM.WriteTVar STM.model_tvars V (snd k) (fst k) v))
             (fun _ => acc))
      (Ret tt) m.

  (** Run a TVar event against the write log [m]: writes go to the log,
      reads see the log first, a new TVar is made at once. *)
  Definition handle_tvar_log
    : forall X, STM.tvarE STM.model_tvars V X -> ST.mem V -> itree E (option (ST.mem V * X)) :=
    fun _ e m =>
      match e with
      | STM.NewTVar _ _ c v =>
          Vis (subevent (H := HE) _ (STM.NewTVar STM.model_tvars V c v))
              (fun x => Ret (Some (m, x)))
      | STM.ReadTVar _ _ c x =>
          match lookup (x, c) m with
          | Some v => Ret (Some (m, v))
          | None =>
              Vis (subevent (H := HE) _ (STM.ReadTVar STM.model_tvars V c x))
                  (fun v => Ret (Some (m, v)))
          end
      | STM.WriteTVar _ _ c x v => Ret (Some (add (x, c) v m, tt))
      end.

  (** Run a transaction against a write log from [m]: a retried [or_else]
      branch leaves the log as it found it. *)
  Definition run_write_log {A} (t : itree (STM.stmE STM.model_tvars V) A) (m : ST.mem V)
    : itree E (ST.mem V * STM.outcome A) :=
    STM.run_transaction handle_tvar_log (fun s _ => s) t m.

End WriteLog.
