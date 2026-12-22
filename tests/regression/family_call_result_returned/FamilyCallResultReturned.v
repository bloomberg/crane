(** A call whose declared result type is a type family, [get : forall t,
    nat -> den t], returns a [crane::obj] in C++; used at a concrete type it
    is recovered at that type: returned from a function of type [nat]
    ([f]) or [bool] ([b]), bound by a [let] at [nat] ([squared]), and
    stored in a list of [nat] ([listed]).  The same holds for a result
    typed by a record's carrier, [car M], at a known record ([carried]).
    Next to [den_fn_result_not_cast], which calls a function-typed value.
    Expected: [t_f = 4], [t_b = 1], [t_squared = 16], [t_listed = 4],
    [t_carried = 5]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module FamilyCallResultReturned.
Inductive ty := TN | TB.

Definition den (t : ty) : Type := match t with TN => nat | TB => bool end.

Definition get (t : ty) (n : nat) : den t :=
  match t with TN => n | TB => Nat.even n end.

Definition f (n : nat) : nat := get TN n.
Definition b (n : nat) : bool := get TB n.
Definition squared (n : nat) : nat := let x : nat := get TN n in x * x.
Definition listed (n : nat) : list nat := [get TN n; n].

Record pointed := Pointed { car : Type; point : car }.
Definition nat_pointed := Pointed nat 5.
Definition point_of (M : pointed) : car M := point M.
Definition carried (n : nat) : nat := point_of nat_pointed.

Definition t_f : nat := f 4.
Definition t_b : nat := if b 4 then 1 else 0.
Definition t_squared : nat := squared 4.
Definition t_listed : nat := hd 0 (listed 4).
Definition t_carried : nat := carried 4.
End FamilyCallResultReturned.

Crane Extraction "family_call_result_returned" FamilyCallResultReturned.
