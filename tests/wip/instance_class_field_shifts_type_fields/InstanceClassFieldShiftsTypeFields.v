(** Crane bug, found extracting qedb ([QCert/ForeignRuntime.v]'s
    [qedb_foreign_operators], whose class is Q*cert's [foreign_operators]):
    an instance of a class whose fields are a type, an [EqDec] of it, a
    [ToStr] of it (a definitional class field) and a second type is
    emitted with the fields misassigned:

    [using unary = bool; using unary_tostr = uint64_t;] and no [binary],
    so [static_assert(Ops<ops>)] fails and every [ops::binary] is [no
    member named 'binary'].  The [ToStr] field is written as a type alias,
    holding what looks like the next type field's value, and the type field
    after it is lost.  With the [binary_dec]/[binary_tostr] fields of the
    original the struct also comes out with [static EqDec<T3>
    binary_dec()], naming an undeclared [T3]; with the [EqDec] field left
    out (only [unary], [unary_tostr], [binary]) extraction stops with the
    anomaly "the recorded nested structs: planned but not printed ops ... no
    longer agree with the plan".  Independent of where the instance is
    written: the same in a [Module] and in a file module.
    Expected: [m = 1 + 10 + 3 = 14]. *)
From Stdlib Require Import Classes.EquivDec.
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.

Module InstanceClassFieldShiftsTypeFields.

Class ToStr (A : Type) := { toStr : A -> nat }.

Class Ops : Type := {
  unary : Set;
  unary_dec :: EqDec unary eq;
  unary_tostr :: ToStr unary;
  binary : Set }.

Definition bool_tostr (b : bool) : nat := if b then 1 else 2.

Definition bool_dec : forall x y : bool, {x = y} + {x <> y}.
Proof. decide equality. Defined.

#[export] Instance ops : Ops :=
  { unary := bool;
    unary_dec := bool_dec;
    unary_tostr := {| toStr := bool_tostr |};
    binary := nat }.

Inductive e {o : Ops} : Set := EU : unary -> e | EB : binary -> e.

Definition f (x : e) : nat :=
  match x with
  | EU u => toStr u + (if equiv_dec u u then 10 else 0)
  | EB b => b
  end.

Definition m : nat := f (EU true) + f (EB 3).

End InstanceClassFieldShiftsTypeFields.

Crane Extraction "instance_class_field_shifts_type_fields" InstanceClassFieldShiftsTypeFields.
