(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The identity constructor, [idm X := X], given where a function takes any
    type constructor.  Written at the erased element it would be the bare
    box, which [crane::rebind_t] keeps erased, so the call passes the tag
    [crane::identity_family], which read at [X] is [X]: as the argument's
    constructor ([t1]), as the result's ([t2]), and as both ([t3]).
    See function_type_family_argument, the same with a function type.
    Expected: extracts under [CRANE_CHECK_IR]; [t1 = 7], [t2 = 9], [t3 = 5]. *)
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
Definition back : forall X, rd X -> idm X := fun X r => r 0.
Definition idf : forall X, idm X -> idm X := fun X x => x.

Definition t1 : nat := compose const later nat 7 1.
Definition t2 : nat := compose const back nat 9.
Definition t3 : nat := compose idf idf nat 5.

End IdentityFamilyArgument.

Crane Extraction "identity_family_argument" IdentityFamilyArgument.
