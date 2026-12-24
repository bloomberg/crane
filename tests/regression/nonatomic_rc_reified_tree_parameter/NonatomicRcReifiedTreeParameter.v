(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Reified trees under [Set Crane NonAtomicRc].  [crane_itree.h] builds,
    links and returns trees as [std::shared_ptr<ITree<R>>], so every tree
    type Crane writes is that pointer too, never the unit's [crane::rc]: a
    tree taken as a parameter, returned, stored in a constructor's field and
    captured by a lambda.  The driver checks the values the [Example]s below
    prove. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
From Crane Require Import Monad.ITreeReified.
From ITree Require Import ITree.
Import ITreeNotations.
Local Open Scope itree_scope.
Set Crane NonAtomicRc.
Module NonatomicRcReifiedTreeParameter.
  Variant voidE : Type -> Type := .
  Fixpoint runv {R : Type} (fuel : nat) (t : itree voidE R) : option R :=
    match fuel with
    | O => None
    | S f => match observe t with RetF r => Some r | TauF t' => runv f t' | VisF e _ => match e with end end
    end.
  Definition obv (t : itree voidE nat) : nat := match runv 500 t with Some n => n | None => 0 end.

  (** A tree as a parameter and as the result. *)
  Definition idt (t : itree voidE nat) : itree voidE nat := Tau t.
  Definition addt (n : nat) (t : itree voidE nat) : itree voidE nat :=
    x <- t ;; Ret (x + n).
  Fixpoint taus (k : nat) (t : itree voidE nat) : itree voidE nat :=
    match k with O => t | S k' => Tau (taus k' t) end.

  (** A tree in a constructor's field. *)
  Inductive held : Type :=
  | Held : itree voidE nat -> nat -> held
  | Pair : held -> held -> held.
  Fixpoint run_held (h : held) : itree voidE nat :=
    match h with
    | Held t n => addt n t
    | Pair a b => x <- run_held a ;; y <- run_held b ;; Ret (x * y)
    end.
  Definition mk_held (t : itree voidE nat) : held := Pair (Held t 1) (Held (idt t) 2).

  (** A tree captured by a lambda. *)
  Definition scale (t : itree voidE nat) : nat -> itree voidE nat :=
    fun k => Tau (x <- t ;; Ret (x * k)).
  Definition apply_all (f : nat -> itree voidE nat) (ks : list nat) : list nat :=
    map (fun k => obv (f k)) ks.

  Definition t : nat := obv (idt (Ret 3)).
  Definition t_add : nat := obv (addt 4 (taus 3 (Ret 5))).
  Definition t_held : nat := obv (run_held (mk_held (taus 2 (Ret 3)))).
  Definition t_scale : list nat := apply_all (scale (idt (Ret 7))) [0; 1; 2; 3].

  Example t_val : t = 3. Proof. reflexivity. Qed.
  Example t_add_val : t_add = 9. Proof. reflexivity. Qed.
  Example t_held_val : t_held = 20. Proof. reflexivity. Qed.
  Example t_scale_val : t_scale = [0; 7; 14; 21]. Proof. reflexivity. Qed.
End NonatomicRcReifiedTreeParameter.
Crane Extraction "nonatomic_rc_reified_tree_parameter" NonatomicRcReifiedTreeParameter.
