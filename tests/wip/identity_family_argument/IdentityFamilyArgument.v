(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The identity constructor, [idm X := X], given where a function takes any
    type constructor: C++ is told [F] is the box, so a value of type [F X]
    is passed boxed to a function that takes an [X].
    Expected: compiles; [t1 = 7].  Actual: "a apply lowered without a type" under
    [CRANE_CHECK_IR]; without it, "no matching function for call to object of
    type '(lambda)'", with 'X' deduced as both [uint64_t] and [crane::obj].
    See function_type_family_argument, the same with a function type.
    Found by cranefuzz (FZ_RANK2). *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module IdentityFamilyArgument.

Definition compose {F G H : Type -> Type}
  (a : forall X, F X -> G X) (b : forall X, G X -> H X) : forall X, F X -> H X :=
  fun X x => b X (a X x).
Definition idm (A : Type) : Type := A.
Definition rd (A : Type) : Type := nat -> A.
Definition const : forall X, idm X -> rd X := fun X x _ => x.
Definition later : forall X, rd X -> rd X := fun X r s => r (s + 2).

Definition t1 : nat := compose const later nat 7 1.

End IdentityFamilyArgument.

Crane Extraction "identity_family_argument" IdentityFamilyArgument.
