(** A generated inductive's converting constructor from another
    instantiation, [template <typename U> List(const List<U> &)], and a
    record's conversion function to another instantiation, are emitted only
    for a type the unit may convert a value of: one written at the erased
    type ([List<crane::obj>]), one a conversion is written to, or one such a
    type's fields hold.  This unit writes neither [list] nor [cell] at the
    erased type, though it erases one (the [box] record), so neither gets
    one, and [List<pb>] does not convert to [List<pa>]: a C++ caller passing
    the wrong list to [count] is a compile error, not a throw of
    "unreachable: inactive constructor field" on the first cons cell (found
    in qedb). *)
From Crane Require Extraction.

Module ListConvertUnrelatedElements.
Record pa := { pa_x : bool }.
Record pb := { pb_y : bool; pb_z : bool }.
Definition count (l : list pa) : bool :=
  match l with nil => false | cons _ _ => true end.
Record cell (A : Type) := { cv : A }.
Definition cell_pa (c : cell pa) : pa := cv _ c.
Record box := { bt : Type; bv : bt }.
Definition boxed : box := {| bt := bool; bv := true |}.
End ListConvertUnrelatedElements.

Crane Extraction "list_convert_unrelated_elements" ListConvertUnrelatedElements.
