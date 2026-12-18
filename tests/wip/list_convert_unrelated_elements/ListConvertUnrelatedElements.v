(** Crane bug: [List<A>] has an implicit converting constructor
      template <typename U> List(const List<U> &)
    for every [U].  When [A] is not convertible from [U] it still
    compiles, and throws "unreachable: inactive constructor field at this
    instantiation" at runtime on the first cons cell.  So a C++ caller that
    passes a [List<U>] where an extracted function takes [List<A>]
    compiles silently and fails only when run.
    Found in qedb: a function changed from [list sql_value] to
    [list host_input]; the C++ caller still built a [List<Sql_value>] and
    called it, which compiled and threw.
    The constructor is emitted only when the program erases a type; the
    [box] record below does that.
    Expected: [List<pb>] is not convertible to [List<pa>] (the
    constructor is constrained on the element conversion, or explicit),
    so the static_assert in the test holds and the bad call is a compile
    error. *)
From Crane Require Extraction.

Module ListConvertUnrelatedElements.
Record pa := { pa_x : bool }.
Record pb := { pb_y : bool; pb_z : bool }.
Definition count (l : list pa) : bool :=
  match l with nil => false | cons _ _ => true end.
Record box := { bt : Type; bv : bt }.
Definition boxed : box := {| bt := bool; bv := true |}.
End ListConvertUnrelatedElements.

Crane Extraction "list_convert_unrelated_elements" ListConvertUnrelatedElements.
