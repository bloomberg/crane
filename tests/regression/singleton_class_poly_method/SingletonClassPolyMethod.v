(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A singleton class whose one method is polymorphic and takes no value
    ([Fail M := fail : forall {X}, M X]) beside one whose method takes a
    value.  The instance [FailOption := @None] is a construction, but of
    [option], not of the class: taking it for the class's construction
    failed with the anomaly "gen_decls: eponymous record has 1 fields but
    its constructor has 0 arguments". *)

From Crane Require Extraction.
From Crane Require Import Mapping.Std.

Module SingletonClassPolyMethod.

Class Ret (M : Type -> Type) := ret : forall {X}, X -> M X.
Class Fail (M : Type -> Type) := fail : forall {X}, M X.

#[global] Instance RetOption : Ret option := @Some.
#[global] Instance FailOption : Fail option := @None.

Definition pick {M} `{Ret M} `{Fail M} (b : bool) : M nat := if b then ret 1 else fail.

Definition picked_true : option nat := pick (M := option) true.
Definition picked_false : option nat := pick (M := option) false.

End SingletonClassPolyMethod.

Crane Extraction "singleton_class_poly_method" SingletonClassPolyMethod.
