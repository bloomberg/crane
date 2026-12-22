(** Crane bug, under [CRANE_CHECK_IR] only: extraction of [sum] fails with
      Crane IR check (typed fit): destination, unrelated, a value of type
      [nat_monoid] put in a slot of type [nat]
    [msum M] returns [car M], a type field of the record [M]; [sum] uses it
    at [nat_monoid], whose carrier is [nat].  With a list or a pair for the
    carrier it fails alike.  Without the check the C++ is right.  The C++
    error of [family_call_result_returned] is a neighbour.
    Found by a hand probe of cranefuzz round 53.
    Expected: extracts; [t = 6]. *)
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
