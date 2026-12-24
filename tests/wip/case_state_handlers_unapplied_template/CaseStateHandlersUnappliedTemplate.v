(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug: two handlers answering [stateT nat (itree voidE)] joined by
    [case_], in reified mode.  A branch is written [[](uint64_t) { return hc;
    }], [hc] a function template given neither its type argument nor the
    event.  Expected: compiles; [t = 129].  Actual: "cannot deduce return type
    'auto' from returned value of type '<overloaded function type>'".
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
