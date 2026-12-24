(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug: two handlers answering [stateT nat (itree voidE)] joined by
    [case_], under the sequential [Monad.ITree], where an action is run as it
    is evaluated and held suspended as a value.  The carrier [itree voidE],
    a type argument of [stateT], is the suspended action
    [crane::fn<_CraneTcArg()>], abstracted over its answer.  Expected:
    compiles; [t] performs to [(3, 3)].  Actual: [hs] suspends
    [itree_case(..)(x, x0)] as if it gave the performed pair, but a handler
    declared at [stateT] answers the suspended action: "no viable conversion"
    to [Monads::stateT<..>].  Found by Ephyra (FZ_RANK2). *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
From Crane Require Import Monad.ITree.
From ITree Require Import ITree Events.State.
Import ITree.Basics.Basics.Monads.
Import ITreeNotations.
Local Open Scope itree_scope.
Module CaseStateHandlersSequentialItree.
  Variant cntE : Type -> Type := Tick : cntE unit | Rd : cntE nat.
  Variant logE : Type -> Type := Log : nat -> logE unit.
  Variant voidE : Type -> Type := .
  Definition hc : cntE ~> stateT nat (itree voidE) := fun _ e s => match e with Tick => Ret (s + 1, tt) | Rd => Ret (s, s) end.
  Definition hl : logE ~> stateT nat (itree voidE) := fun _ e s => match e with Log n => Ret (s * 3 + n, tt) end.
  Definition hs : cntE +' logE ~> stateT nat (itree voidE) := case_ hc hl.
  Definition t : itree voidE (nat * nat) := hs _ (inl1 Rd) 3.
End CaseStateHandlersSequentialItree.
Crane Extraction "case_state_handlers_sequential_itree" CaseStateHandlersSequentialItree.
