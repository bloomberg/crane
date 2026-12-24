(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug: a function taking a reified tree, under [Set Crane
    NonAtomicRc].  Its parameter is declared [crane::rc<ITree<uint64_t>>],
    while trees are built, and returned, as [std::shared_ptr<ITree<..>>].
    Expected: compiles; [t = 3].  Actual: "no viable conversion from
    'std::shared_ptr<ITree<..>>' to 'const crane::rc<ITree<..>>'".
    Found by Ephyra (FZ_RANK2), there as "no matching function for call". *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
From Crane Require Import Monad.ITreeReified.
From ITree Require Import ITree Events.State.
Import ITree.Basics.Basics.Monads.
Import ITreeNotations.
Local Open Scope itree_scope.
Set Crane NonAtomicRc.
Module NonatomicRcReifiedTreeParameter.
  Variant cntE : Type -> Type := Tick : cntE unit | Rd : cntE nat.
  Variant logE : Type -> Type := Log : nat -> logE unit.
  Variant voidE : Type -> Type := .
  Fixpoint runv {R : Type} (fuel : nat) (t : itree voidE R) : option R :=
    match fuel with
    | O => None
    | S f => match observe t with RetF r => Some r | TauF t' => runv f t' | VisF e _ => match e with end end
    end.
  Definition obv (t : itree voidE nat) : nat := match runv 500 t with Some n => n | None => 0 end.
  Definition idt (t : itree voidE nat) : itree voidE nat := Tau t.
  Definition t : nat := obv (idt (Ret 3)).
End NonatomicRcReifiedTreeParameter.
Crane Extraction "nonatomic_rc_reified_tree_parameter" NonatomicRcReifiedTreeParameter.
