(** Crane bug: compile error, "no viable conversion from returned value of
    type 'crane::obj' to function return type 'uint64_t'".  [get]'s result
    type is [den t], computed from its argument, so its C++ returns a
    [crane::obj]; a function of type [nat] that returns the call writes
      uint64_t f(uint64_t n) { return get(Ty::TN, n); }
    with no cast back.  The same holds for a call bound by a [let] at [nat]
    ([squared]), put in a list ([listed]), or at [bool]; as an operand of [+]
    or an argument of a function on [nat], the call is cast.  A result typed
    by a record's carrier, [car M], fails alike at a known record
    ([carried]).
    Next to [den_fn_result_not_cast], which calls a function-typed value.
    Found while adding a typed evaluator to cranefuzz (round 53).
    Expected: compiles; [t_f = 4], [t_b = 1], [t_squared = 16], [t_listed = 4],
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
