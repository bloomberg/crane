(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A reified tree interpreted by two handlers joined by [case_]: [trigger Rd]
    at [cntE +' logE] is [trigger (subevent Rd)] at [ReSum_inl], so the tree
    must hold the event as [inl1 Rd], and [t = 5].  The injection was read as
    the identity, the tree held a bare [CntE], and the interpreter, reading
    its event at [Sum1<CntE, logE, _>], aborted with [std::bad_any_cast].
    Found by Ephyra (FZ_RANK2). *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
From Crane Require Import Monad.ITreeReified.
From ITree Require Import ITree Events.State.
Import ITree.Basics.Basics.Monads.
Import ITreeNotations.
Local Open Scope itree_scope.
Module InterpCaseHandlerBadAnyCast.
  Variant cntE : Type -> Type := Tick : cntE unit | Rd : cntE nat.
  Variant logE : Type -> Type := Log : nat -> logE unit.
  Variant voidE : Type -> Type := .
  Fixpoint runv {R : Type} (fuel : nat) (t : itree voidE R) : option R :=
    match fuel with
    | O => None
    | S f => match observe t with RetF r => Some r | TauF t' => runv f t' | VisF e _ => match e with end end
    end.
  Definition obv (t : itree voidE nat) : nat := match runv 500 t with Some n => n | None => 0 end.
  Definition hc : cntE ~> itree voidE := fun _ e => match e with Tick => Ret tt | Rd => Ret 4 end.
  Definition hl : logE ~> itree voidE := fun _ e => match e with Log n => Ret tt end.
  Definition hp : cntE +' logE ~> itree voidE := case_ hc hl.
  Definition t : nat := obv (interp hp (x <- trigger Rd ;; Ret (x + 1))).
End InterpCaseHandlerBadAnyCast.
Crane Extraction "interp_case_handler_bad_any_cast" InterpCaseHandlerBadAnyCast.
