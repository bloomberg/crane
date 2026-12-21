(** Ephyra round 40: [twice] whose [f] is the text operation mapping
    [mb_get] applied to a curried [Just] payload and a default, both of type
    [(nat -> nat) -> nat -> nat].  The default is built at the grouping the
    call writes the payload at, curried, so the mapping's
    [_m.has_value() ? *_m : _d] has one operand type; the closure handed to
    [twice] takes one argument, as [f]'s slot does.  Expected: [t = 10]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Descriptor.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Inductive maybe (A : Type) : Type := Nothing | Just (x : A).
Arguments Nothing {A}.
Arguments Just {A} x.
Definition mb_get {A : Type} (m : maybe A) (d : A) : A := match m with Nothing => d | Just x => x end.
Module TM.
Local Open Scope pstring_scope.
#[global] Instance maybe_mapping (A : Type) : TypeMapping (maybe A) :=
  {| type_headers := ["optional"];
     type_cpp := Crane.Cpp.Apply "std::optional" [Crane.Cpp.TypeArg (Crane.Cpp.StoredComponent "element")];
     type_components := [{| component_name := "element"; component_type := FieldType (Ref (@Just A)) 0 |}];
     type_copy := CopyComponents ["element"]; type_access := ReadOnlyValue (ReadByComponents ["element"]);
     type_views := NoViews (maybe A);
     type_interface := AlgebraicInterface
       [{| ctor_source := Ref (@Nothing A); ctor_build := Expr "std::optional<%stored(element)>{}";
           ctor_view := Some {| view_requirement := CanonicalObservation; case_test := "!%scrut.has_value()"; case_fields := [] |} |};
        {| ctor_source := Ref (@Just A); ctor_build := Expr "std::optional<%stored(element)>{%a0}";
           ctor_view := Some {| view_requirement := CanonicalObservation; case_test := "%scrut.has_value()";
                                case_fields := [(0, CanonicalBorrowProjection "*%scrut")] |} |}];
     type_model := Structural; type_lifetime := NativeRAII; type_release := OrdinaryRelease; type_numerals := None |}.
#[global] Instance mb_get_mapping : OperationMapping (Ref (@mb_get)) :=
  {| operation_headers := ["optional"];
     operation_cpp := Expr "[](const auto& _m, auto _d) { return _m.has_value() ? *_m : _d; }(%arg(m), %arg(d))";
     operation_contract := PureOperation [{| argument_name := "m"; argument_use := Read |}; {| argument_name := "d"; argument_use := Read |}] ReturnValue [] |}.
End TM.
Import TM.
Module MappedOperationFlatLambdaArgument.
Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).
Definition t : nat :=
  twice (mb_get (Just (fun (k : nat -> nat) (n : nat) => k (n + 1))) (fun (k : nat -> nat) (n : nat) => k n)) (fun n => n * 2) 3.
End MappedOperationFlatLambdaArgument.
Crane Extraction "mapped_operation_flat_lambda_argument" MappedOperationFlatLambdaArgument.
