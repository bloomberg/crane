(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Two handlers answering [stateT nat (itree voidE)] joined by [case_], in
    reified mode, interpreted by [interp_state] over a tree triggering [Rd]
    in the sum.  Each handler is passed to [itree_case] as a forwarding
    lambda instantiated at the box, not eta-expanded against the state the
    combined handler takes; the combined handler is applied to the event and
    the state, which [itree_case] hands to a handler declared at [stateT] in
    two calls; and the event triggered in [cntE +' logE] is held injected on
    the left side of the sum.  [t = 129], as Rocq computes it.  Found by Ephyra
    (FZ_RANK2). *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
From Crane Require Import Monad.ITreeReified.
From ITree Require Import ITree Events.State.
Import ITree.Basics.Basics.Monads.
Import ITreeNotations.
Local Open Scope itree_scope.
Module CaseStateHandlersUnappliedTemplate.
  Variant cntE : Type -> Type := Tick : cntE unit | Rd : cntE nat.
  Variant logE : Type -> Type := Log : nat -> logE unit.
  Variant voidE : Type -> Type := .
  Fixpoint runv {R : Type} (fuel : nat) (t : itree voidE R) : option R :=
    match fuel with
    | O => None
    | S f => match observe t with RetF r => Some r | TauF t' => runv f t' | VisF e _ => match e with end end
    end.
  Definition obv2 (t : itree voidE (nat * nat)) : nat := match runv 500 t with Some (a, b) => a * 31 + b | None => 0 end.
  Definition hc : cntE ~> stateT nat (itree voidE) := fun _ e s => match e with Tick => Ret (s + 1, tt) | Rd => Ret (s, s) end.
  Definition hl : logE ~> stateT nat (itree voidE) := fun _ e s => match e with Log n => Ret (s * 3 + n, tt) end.
  Definition hs : cntE +' logE ~> stateT nat (itree voidE) := case_ hc hl.
  Definition t : nat := obv2 (interp_state hs (x <- trigger Rd ;; Ret (x + 1)) 4).
End CaseStateHandlersUnappliedTemplate.
Crane Extraction "case_state_handlers_unapplied_template" CaseStateHandlersUnappliedTemplate.
