(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Under the sequential [Monad.ITree] an action is run where it is written,
    so there is no tree to inspect or interpret.  A program that needs one --
    [interp], [interp_state], [mrec], a match on [observe], handlers joined by
    [case_] -- is refused with a message saying so, where [interp] was refused
    for a constructor view of [go] and [case_] gave C++ that did not compile
    (found by Ephyra, FZ_RANK2).  A handler by itself, an action passed around
    unrun, and [case_] at plain functions are accepted. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Crane Require Import Monad.ITree.
From ITree Require Import
  ITree Events.State Interp.Handler Interp.Recursion Basics.CategoryOps.
Import ITree.Basics.Basics.Monads.
Import ITreeNotations.
Local Open Scope itree_scope.

Variant cntE : Type -> Type := Tick : cntE unit | Rd : cntE nat.
Variant logE : Type -> Type := Log : nat -> logE unit.
Variant voidE : Type -> Type := .

Module SequentialItreeRefusesInterpretation.
  Definition hc : cntE ~> stateT nat (itree voidE) :=
    fun _ e s => match e with Tick => Ret (s + 1, tt) | Rd => Ret (s, s) end.
  Definition direct : itree voidE (nat * nat) := '(s, _) <- hc _ Tick 3 ;; hc _ Rd s.

  Definition with_handler (h : cntE ~> stateT nat (itree voidE)) : itree voidE (nat * nat) :=
    h _ Rd 3.
  Definition passed : itree voidE (nat * nat) := with_handler hc.

  Definition f (n : nat) : itree voidE nat := Ret (n + 1).
  Definition g (b : bool) : itree voidE nat := Ret (if b then 1 else 2).
  Definition functions : itree voidE nat := (case_ (C := ktree voidE) (bif := sum) f g) (inl 4).
End SequentialItreeRefusesInterpretation.
Crane Extraction "sequential_itree_refuses_interpretation" SequentialItreeRefusesInterpretation.

Definition hl : logE ~> stateT nat (itree voidE) :=
  fun _ e s => match e with Log n => Ret (s * 3 + n, tt) end.
Definition pc : cntE ~> itree voidE := fun _ e => match e with Tick => Ret tt | Rd => Ret 3 end.
Definition pl : logE ~> itree voidE := fun _ e => match e with Log n => Ret tt end.
Definition prog : itree cntE nat := trigger Tick ;; trigger Rd.

Module JoinedStateHandlers.
  Definition h : cntE +' logE ~> stateT nat (itree voidE) :=
    case_ SequentialItreeRefusesInterpretation.hc hl.
  Definition t : itree voidE (nat * nat) := h _ (inl1 Rd) 3.
End JoinedStateHandlers.
Fail Crane Extraction "refused_joined_state_handlers" JoinedStateHandlers.

Module JoinedHandlers.
  Definition h : cntE +' logE ~> itree voidE := case_ pc pl.
  Definition t : itree voidE nat := h _ (inl1 Rd).
End JoinedHandlers.
Fail Crane Extraction "refused_joined_handlers" JoinedHandlers.

Module JoinedInHandlerCategory.
  Definition h : Handler (cntE +' logE) voidE := case_ (C := Handler) pc pl.
  Definition t : itree voidE nat := h _ (inl1 Rd).
End JoinedInHandlerCategory.
Fail Crane Extraction "refused_joined_in_handler_category" JoinedInHandlerCategory.

Module Interpreted.
  Definition t : itree voidE nat := interp pc prog.
End Interpreted.
Fail Crane Extraction "refused_interpreted" Interpreted.

Module InterpretedInState.
  Definition t : itree voidE (nat * nat) :=
    interp_state SequentialItreeRefusesInterpretation.hc prog 3.
End InterpretedInState.
Fail Crane Extraction "refused_interpreted_in_state" InterpretedInState.

Module MutuallyRecursive.
  Definition body : cntE ~> itree (cntE +' voidE) :=
    fun _ e => match e with Tick => Ret tt | Rd => Ret 3 end.
  Definition t : itree voidE nat := mrec body Rd.
End MutuallyRecursive.
Fail Crane Extraction "refused_mutually_recursive" MutuallyRecursive.

Module Observed.
  Definition t (p : itree cntE nat) : nat := match observe p with RetF n => n | _ => 0 end.
End Observed.
Fail Crane Extraction "refused_observed" Observed.
