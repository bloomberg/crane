(** A lambda handed to [id] (declared at [crane::obj]) whose body calls
    [fold_right] at [list nat].  Only the lambda's result is boxed; its body
    keeps [List<uint64_t>].  [f = 1].  Ephyra round 31. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module IdBoxShapeInBody.

Definition f : nat :=
  fold_left (fun a e => a + e)
    ((id (fun _ : nat => fold_right (fun (e : nat) (acc : list nat) => acc) (@nil nat) (@nil nat))) 0) 1.

End IdBoxShapeInBody.

Crane Extraction "id_box_shape_in_body" IdBoxShapeInBody.
