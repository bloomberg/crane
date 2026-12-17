From Stdlib Require Import MSets.

From Crane Require Import Mapping.NatInt.

Module FunSet := MSetList.Make OrdersEx.Nat_as_OT.


(* simple test function that creates a set, places one nat in it,
   then checks if the set contains the nat. *)
Definition test_set (n : nat) : bool :=
  FunSet.mem n (FunSet.add n FunSet.empty).


Crane Extraction "nat_module_missing_members" test_set.
