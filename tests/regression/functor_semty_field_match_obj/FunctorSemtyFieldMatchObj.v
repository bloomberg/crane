(** From qedb's verified SQL parser: an inductive in a functor whose field
    has the parameter's type [nt_semty x] is stored as a [crane::obj] in the
    functor's struct, while the application [R := P D] names the field's
    type ([D.nt_semty x], [option (value x)]).  A branch reads the field
    out of the box at the canonical erased shape, and a constructor boxes
    its argument at that shape: an option, a generated inductive, and a
    parameterised inductive's field are all matched correctly. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
Module Type T.
  Parameter nt : Type.
  Parameter nt_semty : nt -> Type.
End T.
Module P (Import D : T).
  Inductive result (x : nt) : Type := unique (v : nt_semty x) | rej.
  Inductive tagged (A : Type) (x : nt) : Type := tag (a : A) (v : nt_semty x) | untag.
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
Definition getA (r : result A) : nat :=
  match r with
  | unique _ v => match v with Some n => n | None => 0 end
  | rej _ => 5
  end.
Definition test : nat := get A (unique A (Some 7)) + get B (unique B None).
Definition test2 : nat := getA (unique A (Some 7)) + getA (unique A None).
Definition getT (x : sym) (r : tagged nat x) : nat :=
  match r with
  | tag _ _ a v => match v with Some _ => a | None => a + 1 end
  | untag _ _ => 9
  end.
Definition test3 : nat := getT A (tag nat A 4 (Some 7)) + getT B (tag nat B 4 None).
Inductive res (A : Type) : Type := Res (a : A) | NoRes.
Module D2 <: T.
  Definition nt := sym.
  Definition nt_semty (x : sym) : Type := res (value x).
End D2.
Module R2 := P D2.
Definition getR (x : sym) (r : R2.result x) : nat :=
  match r with
  | R2.unique _ v => match v with Res _ _ => 1 | NoRes _ => 2 end
  | R2.rej _ => 3
  end.
Definition test4 : nat := getR A (R2.unique A (Res _ 7)) + getR B (R2.unique B (NoRes _)).
End FunctorSemtyFieldMatchObj.
Crane Extraction "functor_semty_field_match_obj" FunctorSemtyFieldMatchObj.
