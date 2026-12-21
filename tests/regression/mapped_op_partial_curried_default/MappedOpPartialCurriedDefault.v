(** Regression: a variant of round 24's [mapped_op_curried_element].  An
    operation mapping that mixes a value of its type variable with a stored
    element ([mb_get : maybe A -> A -> A] as [_m.has_value() ? *_m : _d],
    over [maybe] mapped to [std::optional]), at [A := nat -> nat -> nat],
    as [map]'s function: [map (mb_get m (fun x _ => x)) l].  The call took
    [A]'s grouping from [map]'s slot (curried), so the default was built
    [crane::fn<crane::fn<uint64_t(uint64_t)>(uint64_t)>] against the flat
    stored element ("incompatible operand types"), and the result was
    applied to one argument as if curried.  A variable a named value's type
    fixes inside a type constructor ([m : maybe A]) now keeps its own
    grouping, and the call, which fills the operation, is made once and
    regrouped into the slot.  The same held for a plain [mb_get].
    [result = 1303].
    Found by cranefuzz (round 44/45, FZ_FUN_POLY=0, seed 45006). *)
From Crane Require Import Mapping.Std.NatInt.
From Corelib Require Import PrimString.
From Crane Require Import Extraction Mapping.Descriptor.
From Stdlib Require Import List.
Import ListNotations.
Inductive maybe (A : Type) : Type := Nothing | Just (x : A).
Arguments Nothing {A}.
Arguments Just {A} x.

Definition mb_get {A : Type} (m : maybe A) (d : A) : A :=
  match m with Nothing => d | Just x => x end.

Module Mappings.
Local Open Scope pstring_scope.

#[export] Instance maybe_mapping (A : Type) : TypeMapping (maybe A) :=
  {| type_headers := ["optional"];
     type_cpp := Crane.Cpp.Apply "std::optional" [Crane.Cpp.TypeArg (Crane.Cpp.StoredComponent "element")];
     type_components := [{| component_name := "element"; component_type := FieldType (Ref (@Just A)) 0 |}];
     type_copy := CopyComponents ["element"];
     type_access := ReadOnlyValue (ReadByComponents ["element"]);
     type_views := NoViews (maybe A);
     type_interface :=
       AlgebraicInterface
         [{| ctor_source := Ref (@Nothing A);
             ctor_build := Expr "std::optional<%stored(element)>{}";
             ctor_view := Some {| view_requirement := CanonicalObservation;
                                  case_test := "!%scrut.has_value()"; case_fields := [] |} |};
          {| ctor_source := Ref (@Just A);
             ctor_build := Expr "std::optional<%stored(element)>{%a0}";
             ctor_view := Some {| view_requirement := CanonicalObservation;
                                  case_test := "%scrut.has_value()";
                                  case_fields := [(0, CanonicalBorrowProjection "*%scrut")] |} |}];
     type_model := Structural;
     type_lifetime := NativeRAII;
     type_release := OrdinaryRelease;
     type_numerals := None |}.

#[export] Instance mb_get_mapping : OperationMapping (Ref (@mb_get)) :=
  {| operation_headers := ["optional"];
     operation_cpp := Expr "[](const auto& _m, auto _d) { return _m.has_value() ? *_m : _d; }(%arg(m), %arg(d))";
     operation_contract :=
       PureOperation
         [{| argument_name := "m"; argument_use := Read |};
          {| argument_name := "d"; argument_use := Read |}]
         ReturnValue [] |}.
End Mappings.
Import Mappings.

Module MappedOpPartialCurriedDefault.

Definition fs (m : maybe (nat -> nat -> nat)) (l : list nat) : list (nat -> nat) :=
  map (mb_get m (fun (x _ : nat) => x)) l.

Definition total (m : maybe (nat -> nat -> nat)) : nat :=
  fold_left (fun acc g => acc + g 5) (fs m [1; 2]) 0.

Definition result : nat := total (Just Nat.add) * 100 + total Nothing.

End MappedOpPartialCurriedDefault.

Crane Extraction "mapped_op_partial_curried_default" MappedOpPartialCurriedDefault.
