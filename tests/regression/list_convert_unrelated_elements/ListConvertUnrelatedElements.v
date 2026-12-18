(** A generated inductive's converting constructor from another
    instantiation, [template <typename U> List(const List<U> &)], is
    constrained on its element conversion, [crane_convertible<A, const U &>].
    So [List<pb>] does not convert to [List<pa>]: a C++ caller passing the
    wrong list to [count] is a compile error, not a throw of "unreachable:
    inactive constructor field" on the first cons cell (found in qedb).  A
    record's conversion function to another instantiation ([cell]) is
    constrained the same way.  [List<crane::obj>] still converts both ways.
    The converting constructor is emitted only when the program erases a
    type; the [box] record does that. *)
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
