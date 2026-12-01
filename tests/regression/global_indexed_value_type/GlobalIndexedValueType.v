(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A store whose value type is chosen by the code: code [0] holds lists,
    every other code numbers.  At a known code the value type [V 0]
    reduces to [list X], so an array made there is an array of lists,
    whether [V] is a notation (a [match] in the type) or a global
    definition (unfolded first), and whether the element type is generic
    or concrete.  The programs are written for [ST.run_global]. *)

From Stdlib Require Import List.
From ITree Require Import Events.Exception ITree.
From Crane Require Monads.ST.
From Crane Require Import Extraction Mapping.NatInt Monads.Error Monads.ITree.

Import Monads.
Import ListNotations.
Local Open Scope monad_scope.

Module Programs.

(** The value types as a global definition. *)
Definition VD (X : Type) (i : nat) : Type :=
  match i with
  | O => list X
  | S _ => X
  end.

(** Lists are stored at code [0] of [VD X]. *)
#[global] Instance code_lists_definition (X : Type) : ST.Code (VD X) (list X) :=
  {| ST.code := 0; ST.code_ok := eq_refl |}.

(** Numbers are stored at code [1] of [VD X]. *)
#[global] Instance code_number_definition (X : Type) : ST.Code (VD X) X :=
  {| ST.code := 1; ST.code_ok := eq_refl |}.

(** The value types as a notation: a [match] in the type. *)
Notation VN X := (fun i : nat => match i with O => list X | S _ => X%type end).

(** Lists are stored at code [0] of [VN X]. *)
#[global] Instance code_lists_notation (X : Type) : ST.Code (VN X) (list X) :=
  {| ST.code := 0; ST.code_ok := eq_refl |}.

Section Generic.

  (** The programs are polymorphic in [R], as [ST.run_global] requires. *)
  Context {R : ST.Refs} {X : Type} {E : Type -> Type}.

  (** [n] empty lists, the second then set to [[x; y]], read back. *)
  Definition lists_notation `{ST.Event R (VN X) -< E} (n : nat) (x y : X)
    : itree E (list (list X)) :=
    arr <- ST.new_array (V := VN X) n [];;
    ST.write_array (V := VN X) arr 1 [x; y];;
    ST.array_to_list (V := VN X) arr.

  (** The same over the global definition. *)
  Definition lists_definition `{ST.Event R (VD X) -< E} (n : nat) (x y : X)
    : itree E (list (list X)) :=
    arr <- ST.new_array (V := VD X) n [];;
    ST.write_array (V := VD X) arr 1 [x; y];;
    ST.array_to_list (V := VD X) arr.

  (** A reference at code [1] holds an [X]. *)
  Definition number_definition `{ST.Event R (VD X) -< E} (x : X) : itree E X :=
    r <- ST.new_ref (V := VD X) x;;
    ST.read_ref (V := VD X) r.

End Generic.

Section Concrete.

  (** The programs are polymorphic in [R], as [ST.run_global] requires. *)
  Context {R : ST.Refs}.

  (** At a concrete element type. *)
  Definition lists_concrete (n : nat)
    : itree (ST.Event R (VD nat) +' exceptE Err) (list (list nat)) :=
    arr <- ST.new_array (V := VD nat) n [];;
    ST.write_array (V := VD nat) arr 0 [7];;
    ST.array_to_list (V := VD nat) arr.

  (** [lists_notation] at [nat]. *)
  Definition via_notation (n : nat) :=
    @lists_notation R nat (ST.Event R (fun i => match i with O => list nat | S _ => nat end)
      +' exceptE Err) _ n 1 2.
  (** [lists_definition] at [nat]. *)
  Definition via_definition (n : nat) :=
    @lists_definition R nat (ST.Event R (VD nat) +' exceptE Err) _ n 3 4.
  (** [number_definition] at [nat]. *)
  Definition number := @number_definition R nat (ST.Event R (VD nat) +' exceptE Err) _ 9.

End Concrete.

(** Codes have no C++ ([ST.Code] is skipped), so neither do these. *)
Crane Extract Skip code_lists_definition.
Crane Extract Skip code_number_definition.
Crane Extract Skip code_lists_notation.

End Programs.

(** In the model: [via_definition 3], run by [ST.run_global]. *)
Example via_definition_model :
  burn 100 (ST.run_global (fun R => Programs.via_definition (R := R) 3))
  = Ret [[]; [3; 4]; []].
Proof. vm_compute. reflexivity. Qed.

Module GlobalIndexedValueType.
  (** [Programs.lists_concrete] at the C++ references. *)
  Definition lists_concrete := @Programs.lists_concrete ST.cpp_refs.
  (** [Programs.via_notation] at the C++ references. *)
  Definition via_notation := @Programs.via_notation ST.cpp_refs.
  (** [Programs.via_definition] at the C++ references. *)
  Definition via_definition := @Programs.via_definition ST.cpp_refs.
  (** [Programs.number] at the C++ references. *)
  Definition number := @Programs.number ST.cpp_refs.
End GlobalIndexedValueType.

Crane Extraction "global_indexed_value_type" GlobalIndexedValueType.
