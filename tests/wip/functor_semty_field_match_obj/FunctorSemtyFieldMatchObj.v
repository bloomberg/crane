(** From qedb's verified SQL parser (ParseALot's [parse_result], Crane
    fe01f01ed): an inductive in a functor whose field has the parameter's
    type [nt_semty x], instantiated with [option (value x)]. A match on
    the field is emitted on the [crane::obj] without a cast:
    [v.has_value()] is [std::any::has_value], true for [None] too, so
    [test] is 2, not 3. In qedb the same match on a [Res] field does not
    compile ([no member named 'v' in 'crane::obj']). *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.
Module Type T.
  Parameter nt : Type.
  Parameter nt_semty : nt -> Type.
End T.
Module P (Import D : T).
  Inductive result (x : nt) : Type := unique (v : nt_semty x) | rej.
End P.
Module FunctorSemtyFieldMatchObj.
Inductive sym : Type := A | B.
Definition value (x : sym) : Type := match x with A => nat | B => bool end.
Module D <: T.
  Definition nt := sym.
  Definition nt_semty (x : sym) : Type := option (value x).
End D.
Module R := P D.
Import R.
Definition get (x : sym) (r : result x) : nat :=
  match r with
  | unique _ v => match v with Some _ => 1 | None => 2 end
  | rej _ => 3
  end.
Definition test : nat := get A (unique A (Some 7)) + get B (unique B None).
End FunctorSemtyFieldMatchObj.
Crane Extraction "functor_semty_field_match_obj" FunctorSemtyFieldMatchObj.
