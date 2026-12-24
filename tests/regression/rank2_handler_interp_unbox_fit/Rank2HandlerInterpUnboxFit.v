(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A handler taken as a rank-2 parameter, [h : cntE ~> itree voidE], given to
    [interp]: [run_h h t := interp h t].  The call names no monad, which only
    its dictionaries say; its result is an [itree voidE nat], not a box.
    Under [CRANE_CHECK_IR] this failed, an erased value put in the result of
    [run_h].  Found by Ephyra (FZ_RANK2).  [t_1 = 6]. *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
From ITree Require Import ITree Events.State.
Import ITree.Basics.Basics.Monads.
Import ITreeNotations.
Local Open Scope itree_scope.

Module Rank2HandlerInterpUnboxFit.
  Variant cntE : Type -> Type := Rd : cntE nat.
  Variant voidE : Type -> Type := .
  Fixpoint runv {R : Type} (fuel : nat) (t : itree voidE R) : option R :=
    match fuel with
    | O => None
    | S f => match observe t with RetF r => Some r | TauF t' => runv f t' | VisF e _ => match e with end end
    end.
  Definition run_h (h : cntE ~> itree voidE) (t : itree cntE nat) : itree voidE nat := interp h t.
  Definition hc : cntE ~> itree voidE := fun _ e => match e with Rd => Ret 5 end.
  Definition t_1 : nat := match runv 100 (run_h hc (x <- trigger Rd ;; Ret (x + 1))) with Some n => n | None => 0 end.
End Rank2HandlerInterpUnboxFit.

Crane Extraction "rank2_handler_interp_unbox_fit" Rank2HandlerInterpUnboxFit.
