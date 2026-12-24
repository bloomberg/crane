(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug, under [CRANE_CHECK_IR] only: two handlers answering [stateT nat
    (itree voidE)] joined by [case_], with no Crane monad module imported, so
    [itree] is extracted as any coinductive type is.  Expected: extracts; [t = 96].
    Actual: "Crane IR check (typed fit)", the name of the handler [hc] put in
    a slot of type [fn(opaque)->opaque] (destination, erase) in [hs].
    Without the check the C++ computes the right value.
    Found by Ephyra (FZ_RANK2). *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
From ITree Require Import ITree Events.State.
Import ITree.Basics.Basics.Monads.
Import ITreeNotations.
Local Open Scope itree_scope.
Module CaseStateHandlersUnmappedTypedFitIr.
  Variant cntE : Type -> Type := Tick : cntE unit | Rd : cntE nat.
  Variant logE : Type -> Type := Log : nat -> logE unit.
  Variant voidE : Type -> Type := .
  Fixpoint runv {R : Type} (fuel : nat) (t : itree voidE R) : option R :=
    match fuel with
    | O => None
    | S f => match observe t with RetF r => Some r | TauF t' => runv f t' | VisF e _ => match e with end end
    end.
  Definition hc : cntE ~> stateT nat (itree voidE) := fun _ e s => match e with Tick => Ret (s + 1, tt) | Rd => Ret (s, s) end.
  Definition hl : logE ~> stateT nat (itree voidE) := fun _ e s => match e with Log n => Ret (s * 3 + n, tt) end.
  Definition hs : cntE +' logE ~> stateT nat (itree voidE) := case_ hc hl.
  Definition obv2 (t : itree voidE (nat * nat)) : nat := match runv 500 t with Some (a, b) => a * 31 + b | None => 0 end.
  Definition t : nat := obv2 (hs _ (inl1 Rd) 3).
End CaseStateHandlersUnmappedTypedFitIr.
Crane Extraction "case_state_handlers_unmapped_typed_fit_ir" CaseStateHandlersUnmappedTypedFitIr.
