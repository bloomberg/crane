(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(** Laws of [Monads.Store]: read after write for any store meeting the
    [HMap] laws, [Store.fill] and [Store.shift] over [nat] locations, and
    [Store.fresh] over the association-list store. *)

From Stdlib Require Import
  Arith.PeanoNat
  Classes.EquivDec
  Lia
.

From ExtLib Require Import
  Structures.Reducible
.

From Crane Require Import
  Monads.Indices
  Monads.Store
  Utils.HAList
  Utils.HMap
.

(** Read-after-write for any store meeting the [HMap] laws. *)
Section StoreLaws.

  Context {K : Type} {V : K -> Type} {M : Type}.
  Context {HM : HMap K V M} {HMO : HMapOk HM}.

  (** Reading back the key just written. *)
  Lemma lookup_add_eq (k : K) (v : V k) (m : M) : lookup k (add k v m) = Some v.
  Proof. apply (proj2 (mapsto_lookup _ _ _ _ _ _)), (mapsto_add_eq _ _ _). Qed.

  (** A write leaves every other key alone. *)
  Lemma lookup_add_neq (k k' : K) (v : V k) (m : M) :
    k <> k' -> lookup k' (add k v m) = lookup k' m.
  Proof.
    intros Hk. destruct (lookup k' m) as [v'|] eqn:E1.
    - apply (proj2 (mapsto_lookup _ _ _ _ _ _)), (mapsto_add_neq _ _ _ m k v k' Hk).
      apply (proj1 (mapsto_lookup _ _ _ _ _ _)), E1.
    - destruct (lookup k' (add k v m)) as [v'|] eqn:E2; [|reflexivity].
      apply (proj1 (mapsto_lookup _ _ _ _ _ _)), (mapsto_add_neq _ _ _ m k v k' Hk) in E2.
      apply (proj2 (mapsto_lookup _ _ _ _ _ _)) in E2. congruence.
  Qed.

End StoreLaws.

(** [Store.fill] and [Store.shift] over [nat] locations. *)
Section NatStore.

  Context {V : nat -> Type} {M : Type}.
  Context {HM : HMap (@idx_key nat nat) (idx_key_type V) M} {HMO : HMapOk HM}.

  (** Element [i] of an array at [b] lives at location [b + i]. *)
  Lemma shift_nat (b i : nat) : Store.shift Nat.le b i = b + i.
  Proof. induction i as [|i IH]; cbn; [lia | rewrite IH; lia]. Qed.

  (** Outside the filled cells the store is unchanged. *)
  Lemma lookup_fill_out idx (v : V idx) (b n : nat) (m : M) (l j : nat) :
    ~ (b <= l < b + n /\ j = idx) ->
    lookup (l, j) (Store.fill Nat.le idx v b n m) = lookup (l, j) m.
  Proof.
    revert b m. induction n as [|n IH]; intros b m Hn; cbn; [reflexivity|].
    rewrite IH by lia. apply lookup_add_neq. intros Hk. injection Hk as -> ->. lia.
  Qed.

  (** Every filled cell holds the fill value. *)
  Lemma lookup_fill_in idx (v : V idx) (b n : nat) (m : M) (l : nat) :
    b <= l < b + n -> lookup (l, idx) (Store.fill Nat.le idx v b n m) = Some v.
  Proof.
    revert b m. induction n as [|n IH]; intros b m Hn; cbn; [lia|].
    destruct (Nat.eq_dec l b) as [->|Hne].
    - rewrite lookup_fill_out by lia. exact (lookup_add_eq (b, idx) v _).
    - apply IH. lia.
  Qed.

End NatStore.

(** [Store.fresh] over the association-list store with [nat] locations
    that [Store.run] uses. *)
Section Fresh.

  Context {V : nat -> Type} {EQD : EqDec (@idx_key nat nat) eq}.

  (** The location [fresh] computes is beyond every bound key's. *)
  Lemma lookup_lt_fresh (m : halist (@idx_key nat nat) (idx_key_type V))
    (k : @idx_key nat nat) (v : idx_key_type V k) :
    lookup k m = Some v -> fst k < Store.fresh Nat.le m.
  Proof.
    unfold Store.fresh, Reducible.fold, Foldable_halist. cbn. intros Hk.
    apply Nat.lt_succ_r.
    assert (Hacc : forall m0 acc, acc <= fold_halist (@idx_key nat nat)
      (fun k0 : @idx_key nat nat => V (snd k0))
      (fun k0 _ => let '(n, _) := k0 in fun acc0 => Nat.max n acc0) acc m0).
    { induction m0 as [|[[n i] w] m0 IH]; intros acc; cbn; [lia|].
      etransitivity; [|apply IH]. lia. }
    generalize 0.
    induction m as [|[[n i] w] m IH]; intros acc; cbn in Hk |- *; [discriminate|].
    revert Hk; destruct (_ == k) as [Heq|Hne]; intros Hk.
    - rewrite <- Heq. cbn. etransitivity; [|apply Hacc]. lia.
    - apply IH, Hk.
  Qed.

  (** So every cell from [fresh] on is unbound. *)
  Lemma lookup_fresh_none (m : halist (@idx_key nat nat) (idx_key_type V)) (l j : nat) :
    Store.fresh Nat.le m <= l -> lookup (l, j) m = None.
  Proof.
    intros Hl. destruct (lookup (l, j) m) as [v|] eqn:E1; [|reflexivity].
    apply lookup_lt_fresh in E1. cbn [fst] in E1. lia.
  Qed.

End Fresh.

(** The cell cores of [Store] are the map's [lookup] and [add]. *)
Section Cells.

  Context {V : nat -> Type} {M : Type}.
  Context {HM : HMap (@idx_key nat nat) (idx_key_type V) M} {HMO : HMapOk HM}.

  (** Reading back the cell just written. *)
  Lemma read_write_cell_eq (l idx : nat) (v : V idx) (m : M) :
    read_cell l idx (write_cell l idx v m) = Some v.
  Proof. exact (lookup_add_eq (l, idx) v m). Qed.

  (** A write leaves every other cell alone. *)
  Lemma read_write_cell_neq (l idx l' idx' : nat) (v : V idx) (m : M) :
    (l, idx) <> (l', idx') ->
    read_cell l' idx' (write_cell l idx v m) = read_cell l' idx' m.
  Proof. exact (lookup_add_neq (l, idx) (l', idx') v m). Qed.

End Cells.
