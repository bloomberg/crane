(** Ephyra round 43 (default): [pick true f g] applied to
    [if sumbool_of_bool true then hd_or 0 (map (fun _ : st nat => 0) [..])
    else 0], with [f], [g] functions of type [nat -> Z]: since
    Specialize reduces a call of a definition on a constructor in the
    parameter it matches (b24b5b197, c90622e3a), extraction fails the
    typed-fit check: a [list nat] put in a slot of type [list Z]
    (destination, unrelated).  [main] extracts it; dropping any of [pick],
    [sumbool_of_bool] or the [st nat] element type makes it pass.

    Blocker: not localised; the reduced term is typed somewhere with the
    element type of [pick]'s function codomain.  Disabling
    [Specialize.reduce_matched] makes it pass.  Expected: [t] is 0. *)

From Crane Require Import Mapping.NatInt Mapping.ZInt.
From Crane Require Extraction.
From Stdlib Require Import List ZArith.
Import ListNotations.
Module ReducedPickListSlotType.
Definition st (A : Type) : Type := nat -> A * nat.
Definition sret {A : Type} (a : A) : st A := fun s => (a, s).
Definition pick {A : Type} (b : bool) (x y : A) : A := if b then x else y.
Definition hd_or {A : Type} (d : A) (l : list A) : A := match l with [] => d | x :: _ => x end.
Definition t : nat :=
  ((fun w50 : Z => Z.to_nat (Z.abs w50) * 2 + (if Z.ltb w50 0%Z then 1 else 0)) ((pick true (fun _ : nat => 0%Z) (fun _ : nat => 0%Z)) (if Sumbool.sumbool_of_bool true then (hd_or 0%nat (map (fun _ : (st nat) => 0%nat) [(sret 2%nat); (sret 0%nat); (sret 0%nat)])) else 0%nat))).
End ReducedPickListSlotType.
Crane Extraction "reduced_pick_list_slot_type" ReducedPickListSlotType.
