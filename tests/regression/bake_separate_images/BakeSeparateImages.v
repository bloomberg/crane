(** A later bake reads a previous image that holds a typed static block.
    Both images must link when extracted separately from their readers. *)
From Crane Require Extraction.
From Corelib Require Import PrimString.

From Crane Require Import Mapping.Std.NatInt Mapping.Descriptor Mapping.Cpp.
From Stdlib Require Import List.
Import Crane.Cpp ListNotations.
Local Open Scope pstring_scope.


Inductive vec (A : Type) : Type := vnil | vcons (a : A) (v : vec A).
Arguments vnil {A}.
Arguments vcons {A} a v.

#[global] Instance vec_mapping (A : Type) : TypeMapping (vec A) :=
  {| type_headers := ["shared_array.h"];
     type_cpp := Apply "crane::shared_array" [TypeArg (StoredComponent "element")];
     type_components :=
       [{| component_name := "element"; component_type := FieldType (Ref (@vcons A)) 0 |}];
     type_copy := UnknownCopy;
     type_access := ReadOnlyValue ReadByConstReference;
     type_views := NoViews (vec A);
     type_interface :=
       AlgebraicInterface
         [{| ctor_source := Ref (@vnil A);
             ctor_build := Expr "crane::shared_array<%stored(element)>{}";
             ctor_view :=
               Some {| view_requirement := CanonicalObservation;
                       case_test := "%scrut.empty()"; case_fields := [] |} |};
          {| ctor_source := Ref (@vcons A);
             ctor_build := Expr "%a1.push_front(%a0)";
             ctor_view :=
               Some {| view_requirement := CanonicalObservation;
                       case_test := "!%scrut.empty()";
                       case_fields :=
                         [(0, CanonicalBorrowProjection "%scrut.front()");
                          (1, OwnedProjection "%scrut.drop(1)")] |} |}];
     type_model := Structural;
     type_lifetime := NativeRAII;
     type_release := OrdinaryRelease;
     type_numerals := None |}.

Definition table : vec nat := vcons 21 (vcons 7 vnil).
Crane Bake table.

Definition head (v : vec nat) : nat :=
  match v with vnil => 0 | vcons x _ => x end.
Definition answer : nat := head table + head table.
Crane Bake answer.

Crane Separate Extraction answer table.
