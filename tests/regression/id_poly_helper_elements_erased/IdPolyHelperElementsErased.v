(** A polymorphic helper [nth_or] instantiated at a function type and
    handed to [id] (declared at [crane::obj]).  The list elements keep
    their callable type [nat -> list nat].  [c = 1].  Ephyra round 31. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module IdPolyHelperElementsErased.

Definition nth_or {A : Type} (l : list A) (n : nat) (d : A) : A := nth n l d.
Definition c : nat :=
  length ((id (nth_or [(fun _ : nat => [7])] 0 (fun _ : nat => @nil nat))) 0).

End IdPolyHelperElementsErased.

Crane Extraction "id_poly_helper_elements_erased" IdPolyHelperElementsErased.
