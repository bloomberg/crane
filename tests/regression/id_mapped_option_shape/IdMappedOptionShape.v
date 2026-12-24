(** An [option nat] mapped to [std::optional] (Mapping.Std) passed through
    [id], declared at [crane::obj], and read back at its own type.
    [m = 4].  Ephyra round 31. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt Mapping.Std.

Module IdMappedOptionShape.

Definition fo (o : option nat) : nat := match o with Some k => k | None => 2 end.
Definition m : nat := fo (id (Some 4)).

End IdMappedOptionShape.

Crane Extraction "id_mapped_option_shape" IdMappedOptionShape.
