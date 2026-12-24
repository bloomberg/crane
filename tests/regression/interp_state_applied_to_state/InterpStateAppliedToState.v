(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** [interp_state h t s], one argument past what [interp_state] declares:
    its result is the alias [stateT nat M nat] applied to the state, an
    [M (nat * nat)] whose monad [M] only the call's dictionaries name.
    Under [CRANE_CHECK_IR] this failed, the call typed at [stateT] itself.
    Found by Ephyra (FZ_RANK2).  [t = 503]. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
From Crane Require Import Monad.ITreeReified.
From ITree Require Import ITree Events.State.
Import ITree.Basics.Basics.Monads.
Import ITreeNotations.
Local Open Scope itree_scope.
Module InterpStateAppliedToState.
  Variant logE : Type -> Type := Log : nat -> logE unit.
  Variant voidE : Type -> Type := .
  Fixpoint runv {R : Type} (fuel : nat) (t : itree voidE R) : option R :=
    match fuel with
    | O => None
    | S f => match observe t with RetF r => Some r | TauF t' => runv f t' | VisF e _ => match e with end end
    end.
  Definition hl : logE ~> stateT nat (itree voidE) := fun _ e s => match e with Log n => Ret (s * 3 + n, tt) end.
  Definition t : nat := match runv 500 (interp_state hl (trigger (Log 1) ;; Ret 7) 5) with Some (a, b) => a * 31 + b | None => 0 end.
End InterpStateAppliedToState.
Crane Extraction "interp_state_applied_to_state" InterpStateAppliedToState.
