(** Functions reading another file's values, only in their bodies; see
    [SepExtInitialisationOrder]. *)
From Stdlib Require Import List.
From CraneTestsRegression.sep_ext_initialisation_order Require Import SepExtInitOrderTable.

Fixpoint sum (l : list nat) (n : nat) : nat :=
  match l with
  | nil => n
  | cons x l' => sum l' (x + n)
  end.

Definition total (n : nat) : nat := sum table n.
Definition late_total (n : nat) : nat := sum late n.
