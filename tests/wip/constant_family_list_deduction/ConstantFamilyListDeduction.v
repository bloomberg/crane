(** Crane bug: compile error, "no matching function for call to 'put'":
    candidate template ignored: deduced conflicting types for parameter 'V'
    ('crane::obj' vs. 'unsigned long long').
    The value family [V] ignores its index, so [V k] is [nat].  The call
    boxes the value, [put(1, crane::obj(5), List<SigT<uint64_t, V>>::nil())],
    but its list is at the alias [V], [uint64_t].  With the family written in place,
    [fun _ => nat], it compiles; so does a function with no list of [V k].
    [Utils.HAList] with such a family fails alike: every [halist_add].
    Found while adding [Utils.HAList] to cranefuzz (round 53).
    Expected: compiles; [t = 1]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module ConstantFamilyListDeduction.
Definition V (_ : nat) : Type := nat.

Definition put {K : Type} (V : K -> Type) (k : K) (v : V k)
    (m : list {k : K & V k}) : list {k : K & V k} := existT _ k v :: m.

Definition t : nat := List.length (put V 1 5 []).
End ConstantFamilyListDeduction.

Crane Extraction "constant_family_list_deduction" ConstantFamilyListDeduction.
