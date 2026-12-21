(** Crane bug, found extracting qedb ([QCert/ForeignRuntime.v]'s
    [qedb_foreign_operators], whose class is Q*cert's [foreign_operators]):
    an instance of a class whose fields are a type, an [EqDec] of it, a
    [ToStr] of it (a class-typed field) and a second type was emitted with
    the fields misassigned: [using unary = bool; using unary_tostr =
    uint64_t;] and no [binary].  With [binary_dec]/[binary_tostr] fields as
    well ([Ops2]) the struct named an undeclared [T3]; with the [EqDec] field
    left out ([Ops3]) extraction stopped with the anomaly "the recorded
    nested structs ... no longer agree with the plan".

    Three causes.  The class-typed field is promoted to an associated type
    and so takes a slot among the class's type variables, but the
    constructor's type arguments were read off the erased type fields only,
    so every later type field landed on its predecessor's name; each
    promoted field now gives one argument, an instance field an erased one,
    which no [using] is written for.  [Ops3]'s fields all counted as types,
    so nothing was promoted and the instance's struct came out empty; a
    field holding an instance now counts as data.  And the inline record
    [{| toStr := ... |}] had no struct for [ops::unary_tostr] to name: the
    [instance_fields] core pass declares it as an instance of its own
    ([ops_unary_tostr]) ahead of the instance.
    Expected: [m = 1 + 10 + 3 = 14], [m2 = 1 + 10 + 3 + 100], [m3 = 1 + 3]. *)
From Stdlib Require Import Classes.EquivDec.
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.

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

(** The original's shape: [binary] has its own [EqDec] and [ToStr]. *)
Class Ops2 : Type := {
  unary2 : Set;
  unary2_dec :: EqDec unary2 eq;
  unary2_tostr :: ToStr unary2;
  binary2 : Set;
  binary2_dec :: EqDec binary2 eq;
  binary2_tostr :: ToStr binary2 }.

Definition nat_tostr (n : nat) : nat := n.

Definition nat_dec : forall x y : nat, {x = y} + {x <> y}.
Proof. decide equality. Defined.

#[export] Instance ops2 : Ops2 :=
  { unary2 := bool;
    unary2_dec := bool_dec;
    unary2_tostr := {| toStr := bool_tostr |};
    binary2 := nat;
    binary2_dec := nat_dec;
    binary2_tostr := {| toStr := nat_tostr |} }.

Inductive e2 {o : Ops2} : Set := EU2 : unary2 -> e2 | EB2 : binary2 -> e2.

Definition f2 (x : e2) : nat :=
  match x with
  | EU2 u => toStr u + (if equiv_dec u u then 10 else 0)
  | EB2 b => toStr b + (if equiv_dec b b then 100 else 0)
  end.

Definition m2 : nat := f2 (EU2 true) + f2 (EB2 3).

(** No [EqDec] field: only [ToStr] sits between the type fields. *)
Class Ops3 : Type := {
  unary3 : Set;
  unary3_tostr :: ToStr unary3;
  binary3 : Set }.

#[export] Instance ops3 : Ops3 :=
  { unary3 := bool;
    unary3_tostr := {| toStr := bool_tostr |};
    binary3 := nat }.

Inductive e3 {o : Ops3} : Set := EU3 : unary3 -> e3 | EB3 : binary3 -> e3.

Definition f3 (x : e3) : nat :=
  match x with
  | EU3 u => toStr u
  | EB3 b => b
  end.

Definition m3 : nat := f3 (EU3 true) + f3 (EB3 3).

End InstanceClassFieldShiftsTypeFields.

Crane Extraction "instance_class_field_shifts_type_fields" InstanceClassFieldShiftsTypeFields.
