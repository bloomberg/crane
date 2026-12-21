(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A definition whose body passes type abstractions ([fun X => nt5 X]),
    made a method of the inductive its first parameter is ([ntc8], a method
    of [box], once a second inductive is in the module).  Fixed: the method
    head read the body's annotations to find the type variables it names,
    the body type of each abstraction among them, and lowered the
    abstraction's own variable, [Bound 1] there, outside its generic
    lambda (CRANE_CHECK_IR: quantified variable 1 reached a C++ type
    unbound).  That variable is no variable of the head. *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module Rank2MethodTypeAbstraction.
  Inductive pt (A : Type) : Type := PL : pt A.
  Inductive box (A : Type) : Type := Box : A -> box A.
  Arguments Box {A}.
  Definition compose_nt {F G H : Type -> Type} (a : forall X, F X -> G X) (b : forall X, G X -> H X) : forall X, F X -> H X :=
    fun X x => b X (a X x).
  Definition nt5 : forall X : Type, box X -> option X := fun _ a => match a with Box x => Some x end.
  Definition nt7 : forall X : Type, option X -> option X := fun _ a => a.
  Definition ntc8 : forall X, box X -> option X := compose_nt (fun X => nt5 X) (fun X => nt7 X).
  Definition t_1 : nat := match ntc8 nat (Box 3) with Some n => n | None => 0 end.
End Rank2MethodTypeAbstraction.

Crane Extraction "rank2_method_type_abstraction" Rank2MethodTypeAbstraction.
