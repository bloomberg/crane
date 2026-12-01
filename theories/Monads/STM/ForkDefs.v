From Crane Require Import Monads.ITree Monads.STM.Schedule.

From Stdlib Require Import List.

Import ListNotations.

From ExtLib Require Import Structures.Monad.

From ITree Require Import Basics.CategoryOps.

Open Scope itree_scope.

(** Split the current thread in two; each continues with one answer. *)
Variant forkE : Type -> Type :=
| Fork : forkE bool.

(** Run [t1] and [t2] as two threads. *)
Definition fork {E} `{forkE -< E} (t1 t2 : itree E unit) : itree E unit :=
  b <- trigger Fork ;;
  if (b : bool) then t1 else t2.

(** Interleave the threads [l], asking [scheduleE] which one steps next;
    arranged so that a scheduleE handler that always returns 0 will be a
    round-robin scheduler. *)
CoFixpoint schedule {E} (l : list (itree (forkE +' E) unit)) : itree (scheduleE +' E) unit :=
  match l with
  | [] => Ret tt
  | _ =>
    Vis (subevent _ (Schedule (length l)))
        (fun n =>
          let l1 := firstn (proj1_sig n) l in
          let l2 := skipn (S (proj1_sig n)) l in
          let t := signth l n in
          match observe t with
          | RetF _ => schedule (l1 ++ l2)
          | TauF t => schedule (l1 ++ l2 ++ [t])
          | VisF (inl1 e) k =>
              match e, k with
              | Fork, k => schedule (l1 ++ l2 ++ [k true; k false])
              end
          | VisF (inr1 e) k => Vis (subevent _ e) (fun x => schedule (l1 ++ l2 ++ [k x]))
          end)
  end.

(** [schedule] under the round-robin scheduler [handle_rr]. *)
Definition schedule_rr {E} (l : list (itree (forkE +' E) unit)) : itree E unit :=
  interp (case_ handle_rr (id_ _)) (schedule l).
