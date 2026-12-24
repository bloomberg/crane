(** [id] (declared at [crane::obj]) applied to a function that eta-reduces
    to a method, [fun l => length l].  The method's value lambda is erased
    before boxing so the callable can be recovered.  [g = 2].  Ephyra
    round 31. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module IdMethodValueUnerased.

Definition g : nat := (id (fun l : list nat => length l)) [4; 5].

End IdMethodValueUnerased.

Crane Extraction "id_method_value_unerased" IdMethodValueUnerased.
