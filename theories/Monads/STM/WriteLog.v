(** Write logs: a transaction's writes kept aside, keyed as the store is
    ([Monads.Store]), and committed at the end. *)

From Crane Require Import Monads.ITree Monads.Store Utils.HMap.
From Crane Require Monads.STM.

From ExtLib Require Import Structures.Reducible.

From ITree Require Import Basics.Basics.

Section WriteLog.

  Context {T : Type} `{STM.TVarClass T} {V : T -> Type}.
  Context {M : Type} `{HMap (@idx_key T T) (idx_key_type V) M}.
  Context {E : Type -> Type} `{HE : STM.Event T V -< E}.

  (** Write every entry of the log [m] to its TVar. *)
  Definition commit_log `{Foldable M (sigT (@idx_key_type T T V))} : M -> itree E unit :=
    fold (fun '(existT _ (loc, idx) v) acc =>
            Vis (subevent (H := HE) _ (STM.WriteTVar T V idx (STM.make_tvar (V idx) loc) v))
                (fun _ => acc))
         (Ret tt).

  (** Run a TVar event against the write log [m]: writes go to the log,
      reads see the log first, a new TVar is made at once. *)
  Definition handle_tvar_log : forall X, STM.Event T V X -> M -> itree E (option (M * X)) :=
    fun _ e m =>
      match e with
      | STM.NewTVar _ _ idx v =>
          Vis (subevent (H := HE) _ (STM.NewTVar T V idx v)) (fun x => Ret (Some (m, x)))
      | STM.ReadTVar _ _ idx x =>
          match read_cell (STM.tvar_index (V idx) x) idx m with
          | Some v => Ret (Some (m, v))
          | None => Vis (subevent (H := HE) _ (STM.ReadTVar T V idx x)) (fun v => Ret (Some (m, v)))
          end
      | STM.WriteTVar _ _ idx x v => Ret (Some (write_cell (STM.tvar_index (V idx) x) idx v m, tt))
      end.

  (** Run a transaction against a write log from [m]: a retried [or_else]
      branch leaves the log as it found it. *)
  Definition run_write_log {A} (t : itree (STM.stmE T V) A) (m : M) : itree E (M * STM.outcome A) :=
    STM.run_transaction handle_tvar_log (fun s _ => s) t m.

End WriteLog.
