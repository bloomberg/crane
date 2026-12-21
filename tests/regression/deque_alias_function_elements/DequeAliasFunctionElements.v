(** Found by Ephyra round 40: under [Mapping.DequeList], a list literal
    whose elements are functions returning a type alias that hides an arrow
    ([st A := nat -> A * nat]) was built at the flattened element type,
    [std::deque<fn<pair(nat, nat)(nat, nat)>>], while [nth_or] is
    instantiated at the curried one, [fn<st<nat>(nat)>] (no matching
    function for call to 'nth_or').  The same for any typed mapping's
    constructor: a test-local [maybe] mapped to [std::optional] built
    [std::optional<...>{f}] from a flat lambda, and [Nothing] at that type
    failed the typed-fit check.

    Fixed: a custom constructor compared the slot's instantiation with its
    own annotation's by grouping alone, and the annotation has the alias
    unfolded, so the two never matched; they are now compared once every
    alias in either is unfolded ([Types.same_through_aliases]), as a
    generated inductive's constructor already was.  Expected: [t = 4]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.DequeList.
From Crane Require Extraction.
From Crane Require Import Mapping.Descriptor.
From Corelib Require Import PrimString.
From Stdlib Require Import List.
Import ListNotations.

Inductive maybe (A : Type) : Type := Nothing | Just (x : A).
Arguments Nothing {A}.
Arguments Just {A} x.

Module TM.
Local Open Scope pstring_scope.
#[export] Instance maybe_mapping (A : Type) : TypeMapping (maybe A) :=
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
End TM.
Import TM.

Module DequeAliasFunctionElements.
Definition st (A : Type) : Type := nat -> A * nat.
Definition sret {A : Type} (a : A) : st A := fun s => (a, s).
Definition nth_or {A : Type} (l : list A) (n : nat) (d : A) : A := nth n l d.
Definition h : st nat := nth_or [fun _ : nat => sret 1; fun _ : nat => sret 2] 1 (fun _ : nat => sret 3) 0.
Definition maybe_or {A : Type} (m : maybe A) (d : A) : A := match m with Nothing => d | Just x => x end.
Definition j : st nat := maybe_or (Just (fun _ : nat => sret 1)) (fun _ : nat => sret 3) 0.
Definition n : st nat := maybe_or (@Nothing (nat -> st nat)) (fun _ : nat => sret 1) 0.
Definition t : nat := fst (h 5) + fst (j 5) + fst (n 5).
End DequeAliasFunctionElements.
Crane Extraction "deque_alias_function_elements" DequeAliasFunctionElements.
