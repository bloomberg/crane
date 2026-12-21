(** A module passed to a functor declares its inline customs as members:
    under [Mapping.Std.NatInt], [Nat.compare] and [Nat.eq_dec] are replacement
    text, and [MSetList.Make OrdersEx.Nat_as_OT] needs them as members of
    the struct [Nat_as_OT] aliases, which the [OrderedType] concept asks
    for. *)

From Stdlib Require Import MSets.

From Crane Require Import Mapping.Std.NatInt.

Module NatModuleMissingMembers.

Module FunSet := MSetList.Make OrdersEx.Nat_as_OT.

(** Creates a set, places one nat in it, then checks if the set contains
    the nat. *)
Definition test_set (n : nat) : bool :=
  FunSet.mem n (FunSet.add n FunSet.empty).

End NatModuleMissingMembers.

Crane Extraction "nat_module_missing_members" NatModuleMissingMembers.
