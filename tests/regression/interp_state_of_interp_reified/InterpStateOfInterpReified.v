(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** In reified ITree mode, [interp_state] of a stateful handler over the
    tree another [interp] returns: [interp_state hl_st (interp hf_sum
    prog16) 5], [hf_sum := case_ hc_tolog hl_fwd].  Expected: the value
    vm_compute gives, 1526.  [prog16]'s [trigger Tick] reached the tree as a
    bare [CntE] rather than [inl1 Tick], and [hc_tolog]'s trigger, which
    [interp] instantiates at [crane::obj], read its response as a box held
    inside the box; both aborted with [std::bad_any_cast].  Found by Ephyra
    round 32 (FZ_RANK2). *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List ZArith NArith Ascii Strings.String Sumbool Compare_dec.
Import ListNotations.
Local Open Scope nat_scope.
Infix "mod" := Nat.modulo (at level 40, no associativity).
Infix "/" := Nat.div.
From Crane Require Import Monad.ITreeReified.
From ITree Require Import ITree Events.State.
Import ITree.Basics.Basics.Monads.
Import ITreeNotations.
Local Open Scope itree_scope.

Module InterpStateOfInterpReified.
  Variant cntE : Type -> Type := Tick : cntE unit | Rd : cntE nat.
  Variant logE : Type -> Type := Log : nat -> logE unit.
  Variant voidE : Type -> Type := .
  Fixpoint runv {R : Type} (fuel : nat) (t : itree voidE R) : option R :=
    match fuel with
    | O => None
    | S f => match observe t with RetF r => Some r | TauF t' => runv f t' | VisF e _ => match e with end end
    end.
  Definition obv2 (t : itree voidE (nat * nat)) : nat := match runv 5000 t with Some (a, b) => (a * 31 + b) mod 10007 | None => 10006 end.
  Definition hl_st : logE ~> stateT nat (itree voidE) := fun _ e s => match e with Log n => Ret ((s * 3 + n) mod 1009, tt) end.
  Definition hc_tolog : cntE ~> itree logE := fun _ e => match e with Tick => trigger (Log 1) | Rd => Ret 4 end.
  Definition hl_fwd : logE ~> itree logE := fun _ e => match e with Log n => trigger (Log (n + 1)) end.
  Definition hf_sum : cntE +' logE ~> itree logE := case_ hc_tolog hl_fwd.
  Definition prog16 : itree (cntE +' logE) nat := trigger Tick ;; trigger Tick ;; Ret 7.
  Definition t_1 : nat := (obv2 (interp_state hl_st (interp hf_sum prog16) 5)) mod 10007.
End InterpStateOfInterpReified.

Crane Extraction "interp_state_of_interp_reified" InterpStateOfInterpReified.
