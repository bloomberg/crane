(** Crane bug, found adding views to qedb: a match that applies a record
    field accessor to the value taken out of an option, [Some v => [f v]],
    read the field as [*_cs.f], which C++ parses as [*(_cs.f)]: no member
    [f] in the [std::optional].  The view [*%scrut] reaches the printer as
    the text [" *"] before the scrutinee, and the leading space hid the
    prefix operator; it now writes [( *_cs).f]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module FieldOfOptionValue.

Record r := { f : nat }.
Definition g (o : option r) : list nat := match o with Some v => [f v] | None => [] end.
Definition m : nat := length (g (Some {| f := 4 |})).

End FieldOfOptionValue.

Crane Extraction "field_of_option_value" FieldOfOptionValue.
