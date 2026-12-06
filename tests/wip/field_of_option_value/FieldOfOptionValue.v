(** Crane bug, found adding views to qedb: a match that applies a record
    field accessor to the value taken out of an option, [Some v => [f v]],
    extracts the field read as [*_cs.f], which C++ parses as [*(_cs.f)]:
    [error: no member named 'f' in 'std::optional<...r>'] and
    [indirection requires pointer operand].  Expected: [(*_cs).f] or
    [_cs->f]; [m = 1].  Present at 7d09795d1. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module FieldOfOptionValue.

Record r := { f : nat }.
Definition g (o : option r) : list nat := match o with Some v => [f v] | None => [] end.
Definition m : nat := length (g (Some {| f := 4 |})).

End FieldOfOptionValue.

Crane Extraction "field_of_option_value" FieldOfOptionValue.
