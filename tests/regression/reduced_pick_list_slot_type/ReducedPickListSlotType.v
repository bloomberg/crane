(** Ephyra round 43 (default): [pick true f g] applied to
    [if sumbool_of_bool true then hd_or 0 (map (fun _ : st nat => 0) [..])
    else 0], with [f], [g] functions of type [nat -> Z].  Specialize's
    reduction of [map] on its list constructor binds the list's tail by a
    [let], so [hd_or]'s argument is lowered as statements with a
    destination.  The conditional, an argument past [pick]'s own, was
    lowered at the slot of the whole call, of type [Z], which [hd_or]'s
    call took as its expected result: [list Z] for the destination of a
    [list nat] (typed fit, destination unrelated).  An excess argument is
    now lowered at the codomain's domain it is passed at.  Expected: [t]
    is 0. *)

From Crane Require Import Mapping.Std.NatInt Mapping.Std.ZInt.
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
