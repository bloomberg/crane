(** A record with a [Type] field used as a class: [msum M] returns [car M],
    and [sum] calls it at [nat_monoid], whose carrier is [nat].  The call
    yields [nat_monoid::car], the alias the instance's struct declares, which
    the IR checks read as [nat].  [t = 6]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module CarrierFoldTypedFit.
Record monoid := Monoid { car : Type; unit : car; op : car -> car -> car }.

Definition nat_monoid := Monoid nat 0 Nat.add.

Definition msum (M : monoid) (l : list (car M)) : car M :=
  fold_right (op M) (unit M) l.

Definition sum (l : list nat) : nat := msum nat_monoid l.

Definition t : nat := sum [1; 2; 3].
End CarrierFoldTypedFit.

Crane Extraction "carrier_fold_typed_fit" CarrierFoldTypedFit.
