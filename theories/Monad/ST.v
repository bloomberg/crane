(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Mutable state: references and arrays in the [itree] of a program, run
    by [run] or [run_global].

    A program is written against an abstract [Refs], the type of
    references and the type of arrays and nothing more, and both runners
    take it polymorphic in them: [forall R : Refs, itree (stE R V +' E) A].
    Inside the program a reference is of an abstract type, so the program
    cannot look into one, forge one, or return one from the run: [Refs]
    has no operation, and only the model, [model_refs], knows that a
    reference is a location.  Extraction maps the reference and array
    types of every [Refs] to C++, a [std::shared_ptr] and a shared
    [std::vector].

    [run] is a local region: in C++ ([run_cpp]) the program has no effect
    but the store and failure, and running it is a value.  [run_global]
    is the store of a whole program: in C++ ([run_global_cpp]) its other
    effects [E] (IO, say) stay in the tree.  In the model the two are the
    same, the events of the store interpreted into a state threaded
    through the events of [E] ([interp]).

    Values of different types share the store through codes: [V c] is the
    type of the values stored at code [c], and a value of type [A] is stored
    at the code a [Code V A] instance gives it, so no operation takes a code
    argument.  [code_const] gives every type its code where all values have
    one type. *)

From Stdlib Require Import
  Arith.PeanoNat
  Classes.EquivDec
  List
  PrimString
.

From ITree Require Import
  Events.Exception
  Events.State
  ITree
.

From Crane Require Import
  Extraction
  Monad.Error
  Monad.ITree
  Utils.HAList
  Utils.ListLength
  Utils.HMap
.

Import Monads.
Import ListNotations.
Local Open Scope monad_scope.

(** The types a program sees: references and arrays holding values of a
    type. *)
Class Refs : Type := {
  ref : Type -> Type;
  array : Type -> Type
}.

(** [A] is stored at code [code], whose values [V code] are of type [A]. *)
Class Code (V : nat -> Type) (A : Type) : Type := {
  code : nat;
  code_ok : V code = A
}.
Arguments code V A {Code}.
Arguments code_ok V A {Code}.

(** In a single-type store every value sits at code [0]. *)
#[global] Instance code_const (A : Type) : Code (fun _ : nat => A) A :=
  {| code := 0; code_ok := eq_refl |}.

(** The primitive effects, each naming the code [c] of the values it
    touches; programs use the code-free operations below instead. *)
Variant stE (R : Refs) (V : nat -> Type) : Type -> Type :=
| NewRef (c : nat) (v : V c) : stE R V (@ref R (V c))
| ReadRef (c : nat) (r : @ref R (V c)) : stE R V (V c)
| WriteRef (c : nat) (r : @ref R (V c)) (v : V c) : stE R V unit
| NewArray (c : nat) (n : nat) (def : V c) : stE R V (@array R (V c))
| ReadArray (c : nat) (arr : @array R (V c)) (i : nat) : stE R V (V c)
| WriteArray (c : nat) (arr : @array R (V c)) (i : nat) (v : V c) : stE R V unit
| ArrayLength (c : nat) (arr : @array R (V c)) : stE R V nat
| EmptyArray (c : nat) : stE R V (@array R (V c)).

Section Operations.

  (** The operations work in any effect type [E] that includes the store
      events. *)
  Context {R : Refs} {V : nat -> Type} {E : Type -> Type} `{stE R V -< E}.

  (** A fresh reference holding [v].  Each operation stores [A] at
      [code V A], casting through [code_ok]. *)
  Definition new_ref {A : Type} `{Code V A} (v : A) : itree E (ref A) :=
    match code_ok V A in _ = X return X -> itree E (ref X) with
    | eq_refl => fun v => trigger (NewRef R V (code V A) v)
    end v.

  (** The current contents of [r]. *)
  Definition read_ref {A : Type} `{Code V A} (r : ref A) : itree E A :=
    match code_ok V A in _ = X return ref X -> itree E X with
    | eq_refl => fun r => trigger (ReadRef R V (code V A) r)
    end r.

  (** Overwrite the contents of [r] with [a]. *)
  Definition write_ref {A : Type} `{Code V A} (r : ref A) (a : A) : itree E unit :=
    match code_ok V A in _ = X return ref X -> X -> itree E unit with
    | eq_refl => fun r a => trigger (WriteRef R V (code V A) r a)
    end r a.

  (** A fresh array of [n] elements, each [def], indexed from [0]. *)
  Definition new_array {A : Type} `{Code V A} (n : nat) (def : A) : itree E (array A) :=
    match code_ok V A in _ = X return X -> itree E (array X) with
    | eq_refl => fun def => trigger (NewArray R V (code V A) n def)
    end def.

  (** A fresh array of no element. *)
  Definition empty_array {A : Type} `{Code V A} : itree E (array A) :=
    match code_ok V A in _ = X return itree E (array X) with
    | eq_refl => trigger (EmptyArray R V (code V A))
    end.

  (** The element at position [i]; an index out of range fails in the
      model and is unchecked in C++. *)
  Definition read_array {A : Type} `{Code V A} (arr : array A) (i : nat) : itree E A :=
    match code_ok V A in _ = X return array X -> itree E X with
    | eq_refl => fun arr => trigger (ReadArray R V (code V A) arr i)
    end arr.

  (** Overwrite the element at position [i] with [v]; the size never
      changes. *)
  Definition write_array {A : Type} `{Code V A} (arr : array A) (i : nat) (v : A)
    : itree E unit :=
    match code_ok V A in _ = X return array X -> X -> itree E unit with
    | eq_refl => fun arr v => trigger (WriteArray R V (code V A) arr i v)
    end arr v.

  (** The number of elements of [arr], fixed when it was made. *)
  Definition array_length {A : Type} `{Code V A} (arr : array A) : itree E nat :=
    match code_ok V A in _ = X return array X -> itree E nat with
    | eq_refl => fun arr => trigger (ArrayLength R V (code V A) arr)
    end arr.

  (** Exchange the elements at positions [i] and [j] of [arr]. *)
  Definition swap_array {A : Type} `{Code V A} (arr : array A) (i j : nat) : itree E unit :=
    vi <- read_array arr i;;
    vj <- read_array arr j;;
    write_array arr i vj;;
    write_array arr j vi.

  (** The elements of [arr] below position [i], in order, in front of
      [acc]: read from position [i - 1] down, each consed on, so the loop
      builds the list in place. *)
  Fixpoint read_below {A : Type} `{Code V A} (arr : array A) (i : nat) (acc : list A)
    : itree E (list A) :=
    match i with
    | O => Ret acc
    | S i' => x <- read_array arr i';; read_below arr i' (x :: acc)
    end.

  (** A snapshot of the elements, in order; later writes do not change it. *)
  Definition array_to_list {A : Type} `{Code V A} (arr : array A) : itree E (list A) :=
    n <- array_length arr;;
    read_below arr n [].

  (** Write [xs] into [arr] from position [i] on. *)
  Fixpoint write_from {A : Type} `{Code V A} (arr : array A) (i : nat) (xs : list A) : itree E unit :=
    match xs with
    | [] => Ret tt
    | x :: xs' => write_array arr i x;; write_from arr (S i) xs'
    end.

  (** A fresh array holding [elems], in order: filled with the first
      element, the others then written over it. *)
  Definition array_of_list {A : Type} `{Code V A} (elems : list A) : itree E (array A) :=
    match elems with
    | [] => empty_array
    | x :: xs =>
      arr <- new_array (length_onto 1 xs) x;;
      write_from arr 1 xs;;
      Ret arr
    end.

End Operations.

(** Left fold of a monadic step over a list, threading an accumulator: the
    shape of an imperative [for] loop. Written as a [Fixpoint] because the
    equivalent [foldM] does not extract well. *)
Fixpoint for_each_with {E : Type -> Type} {A B : Type}
  (xs : list A) (v : B) (f : B -> A -> itree E B) : itree E B :=
  match xs with
  | nil => Ret v
  | h :: t => v' <- f v h;; for_each_with t v' f
  end.

(** * The model *)

(** An array is the location of its first element and its size. *)
Variant ArrayLoc (A : Type) : Type := MkArrayLoc (base size : nat).
Arguments MkArrayLoc {A} base size.

(** A reference is a location; an array its first location and size. *)
Definition model_refs : Refs := {| ref := fun _ => nat; array := ArrayLoc |}.

(** A store key is a location and a code; its value has the code's type. *)
Definition key_type (V : nat -> Type) (k : nat * nat) : Type := V (snd k).

(** The store: a heterogeneous association list from keys to values. *)
Definition mem (V : nat -> Type) : Type := halist (nat * nat) (key_type V).

(** Decided by a transparent term, so that a lookup in a closed store
    computes. *)
Definition key_eq_dec (x y : nat * nat) : {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

(** Keys compared by [key_eq_dec], for the [halist] map. *)
#[global] Instance key_eq_dec_instance : EqDec (nat * nat) eq := key_eq_dec.

(** The store's map operations: [halist] lookup and update. *)
#[global] Instance hmap (V : nat -> Type) : HMap (nat * nat) (key_type V) (mem V) :=
  @HMap_halist (nat * nat) (key_type V) eq_equivalence key_eq_dec_instance.

(** The map laws hold for the store, so the [HMap] lemmas apply to it. *)
#[global] Instance hmap_ok (V : nat -> Type) : HMapOk (hmap V) :=
  hmap_ok_halist (nat * nat) (key_type V).

Section Model.

  (** The model raises its failures in [E]. *)
  Context {V : nat -> Type} {E : Type -> Type} `{exceptE Err -< E}.

  (** The location a new reference or array starts at: one past the largest
      location in use. *)
  Definition fresh (m : mem V) : nat :=
    S (fold_halist (nat * nat) (key_type V) (fun k _ acc => Nat.max (fst k) acc) 0 m).

  (** [n] cells from [key] on, each holding [v]. *)
  Fixpoint fill (c : nat) (v : V c) (key n : nat) (m : mem V) : mem V :=
    match n with
    | O => m
    | S n' => fill c v (S key) n' (add (key, c) v m)
    end.

  (** One event as a store transformer; a missing cell or an index out of
      range raises [Err] through [failwith]. *)
  Definition handle : stE model_refs V ~> stateT (mem V) (itree E) :=
    fun _ e m =>
    match e with
    | NewRef _ _ c v => let l := fresh m in Ret (add (l, c) v m, l)
    | ReadRef _ _ c l =>
      match lookup (l, c) m with
      | Some v => Ret (m, v)
      | None => failwith "read_ref: no such reference"%pstring
      end
    | WriteRef _ _ c l v => Ret (add (l, c) v m, tt)
    | NewArray _ _ c n def =>
      let b := fresh m in Ret (fill c def b n m, MkArrayLoc b n)
    | ReadArray _ _ c a i =>
      let '(MkArrayLoc b n) := a in
      if Nat.ltb i n then
        match lookup (b + i, c) m with
        | Some v => Ret (m, v)
        | None => failwith "read_array: no such cell"%pstring
        end
      else failwith "read_array: index out of range"%pstring
    | WriteArray _ _ c a i v =>
      let '(MkArrayLoc b n) := a in
      if Nat.ltb i n then Ret (add (b + i, c) v m, tt)
      else failwith "write_array: index out of range"%pstring
    | ArrayLength _ _ c a => let '(MkArrayLoc _ n) := a in Ret (m, n)
    | EmptyArray _ _ c => Ret (m, MkArrayLoc (fresh m) 0)
    end.

  (** [handle] on store events; every other event is passed through with
      the store unchanged. *)
  Definition handle_leave_rest : (stE model_refs V +' E) ~> stateT (mem V) (itree E) :=
    fun _ e m =>
    match e with
    | inl1 e0 => handle _ e0 m
    | inr1 e0 => r <- trigger e0;; Ret (m, r)
    end.

  (** A whole program as a store transformer. *)
  Definition interp : itree (stE model_refs V +' E) ~> stateT (mem V) (itree E) :=
    interp_state handle_leave_rest.

End Model.

(** A program polymorphic in its references and arrays, run from the empty
    store. *)
Definition run {V : nat -> Type} {E : Type -> Type} `{exceptE Err -< E} {A : Type}
  (f : forall R : Refs, itree (stE R V +' E) A) : itree E A :=
  ITree.map snd (interp _ (f model_refs) (@empty _ _ _ (hmap V))).

(** [run] for a store whose value types mention the references and arrays
    themselves, such as a reference to an array: [V] takes the [Refs]. *)
Definition run_dependent {V : Refs -> nat -> Type} {E : Type -> Type} `{exceptE Err -< E}
  {A : Type} (f : forall R : Refs, itree (stE R (V R) +' E) A) : itree E A :=
  ITree.map snd (interp _ (f model_refs) (@empty _ _ _ (hmap (V model_refs)))).

(** The store of a whole program, whose other effects [E] remain: in the
    model it is [run], from the empty store; in C++ it is [run_global_cpp]. *)
Definition run_global {V : nat -> Type} {E : Type -> Type} `{exceptE Err -< E} {A : Type}
  (f : forall R : Refs, itree (stE R V +' E) A) : itree E A :=
  run f.

(** [run_global] for value types that mention the references and arrays,
    as [run_dependent] is for [run]. *)
Definition run_global_dependent {V : Refs -> nat -> Type} {E : Type -> Type}
  `{exceptE Err -< E} {A : Type} (f : forall R : Refs, itree (stE R (V R) +' E) A)
  : itree E A :=
  run_dependent f.

(** * Extraction *)

From Crane Require Import Mapping.Descriptor Mapping.Cpp.
Import Crane.Cpp.

(** The references and arrays the extracted program is written against:
    their types are mapped below, whatever [Refs] they come from. *)
Axiom cpp_refs : Refs.

(** Runs a program in C++: the extracted program performs its effects
    where it is written, so running it is calling it. *)
Axiom run_cpp : forall {V : nat -> Type} {A : Type},
  itree (stE cpp_refs V +' exceptE Err) A -> A.

(** Runs a whole program in C++: its store events happen where they are
    written, so what is left is the program with its other effects. *)
Axiom run_global_cpp : forall {V : nat -> Type} {E : Type -> Type} {A : Type},
  itree (stE cpp_refs V +' E) A -> itree E A.

(** The events and the codes have no C++: the operations are mapped
    directly and take no code. *)
Crane Extract Skip stE.
Crane Extract Skip Code.
Crane Extract Skip code.
Crane Extract Skip code_ok.
Crane Extract Skip code_const.

(** [run_cpp t] is just [t]: its effects already happened. *)
#[global] Instance run_cpp_mapping : OperationMapping (Ref (@run_cpp)) := pass_through [] "t" [].
(** [run_global_cpp t] is just [t], whose remaining effects run as it does. *)
#[global] Instance run_global_cpp_mapping : OperationMapping (Ref (@run_global_cpp)) :=
  pass_through [] "t" [].
(** [Refs] holds only types, so it is a one-constructor enum in C++. *)
#[global] Instance cpp_refs_mapping : OperationMapping (Ref cpp_refs) :=
  pure [] [] (Verbatim "Refs::BUILD_REFS").

(** References and arrays are typed mappings: a reference is a
    [std::shared_ptr<A>] and an array a [std::shared_ptr<std::vector<A>>],
    each a mutable handle passed by const reference and owned by the shared
    pointer ([NativeRAII]).  A reference has a read view, [const A*], and a
    writable view, [A*]; an array a read view, [std::span<const A>], and a
    writable view, [std::span<A>] -- an array of [bool]s is a
    [std::valarray<bool>], which a span views; all borrow-only (a copy would not be the same reference or array): a
    generated function that only reads one takes the read view, one that
    writes it the writable view, one that keeps it the handle by value.
    Either, used only through its views where it is created, is a local
    ([LocalStorage]).  Shared pointers do not collect cycles of
    references. *)


(** The [Refs] a program is written against is a C++ value with nothing
    in it: the operations take no such argument. *)
Crane Extraction Implicit new_ref [R].
Crane Extraction Implicit read_ref [R].
Crane Extraction Implicit write_ref [R].
Crane Extraction Implicit new_array [R].
Crane Extraction Implicit empty_array [R].
Crane Extraction Implicit read_array [R].
Crane Extraction Implicit write_array [R].
Crane Extraction Implicit array_length [R].
Crane Extraction Implicit read_below [R].
Crane Extraction Implicit array_to_list [R].
Crane Extraction Implicit write_from [R].
Crane Extraction Implicit array_of_list [R].

(** The conversions between arrays and lists are loops in C++.  A use of
    [array_of_list] at an element type whose array has a mapping of its own
    ([std::valarray] for [bool]s) calls a definition of its own at that
    type ([array_of_list_bool]), so that the array it makes is that
    container: the generic function makes the generic one. *)
Crane Loopify read_below write_from.

(** A reference is a [std::shared_ptr<A>], viewed as [const A*] or [A*]:
    the address of what it points to, so that a read or write through the
    view of an owner is one through the owner, [*p]. *)
#[global] Instance ref_mapping (R : Refs) (A : Type)
  : TypeMapping (@ref R A) :=
  {| type_headers := ["memory"%pstring];
     type_cpp := Crane.Cpp.Apply "std::shared_ptr"
                   [Crane.Cpp.TypeArg (Crane.Cpp.StoredComponent "contents")];
     type_components :=
       [{| component_name := "contents"; component_type := KnownType A |}];
     type_copy := RetainIdentity;
     type_access := MutableHandle HandleByConstReference;
     type_views :=
       ReadWriteViews
         {| view_headers := [];
            view_cpp := Crane.Cpp.Pointer (Crane.Cpp.Const (Crane.Cpp.StoredComponent "contents"));
            view_from_canonical := "&*%value";
            view_escape := BorrowOnly |}
         {| view_headers := [];
            view_cpp := Crane.Cpp.Pointer (Crane.Cpp.StoredComponent "contents");
            view_from_canonical := "&*%value";
            view_escape := BorrowOnly |}
         "%view";
     type_interface := AbstractInterface;
     type_model := Identity;
     type_lifetime := NativeRAII;
     type_release := OrdinaryRelease;
     type_numerals := None |}%pstring.

(** A reference used only through its views where it is created lives in
    a local: [A x = v;], its views [&x]. *)
#[global] Instance ref_local (R : Refs) (A : Type)
  : LocalStorage (@ref R A) :=
  {| local_cpp := Crane.Cpp.StoredComponent "contents";
     local_view := "&%value";
     local_constructions :=
       [{| initialised_by := Ref (@new_ref); initialiser := Crane.Cpp.Arg "v" |}] |}%pstring.

(** [new_ref] is [std::make_shared], taking ownership of [v]. *)
#[global] Instance new_ref_mapping : OperationMapping (Ref (@new_ref)) :=
  {| operation_headers := ["memory"];
     operation_cpp := Structured (Call "std::make_shared" [StoredComponent "contents"] [(Arg "v")]);
     operation_contract :=
       EffectfulOperation
         [{| argument_name := "v"; argument_use := Take |}]
         (ReturnFreshIdentity
            [{| initial_component := "contents";
                initial_source_argument := Some "v";
                initial_multiplicity := InitialiseOnce |}])
         [] |}%pstring.

(** [read_ref] dereferences the read view. *)
#[global] Instance read_ref_mapping : OperationMapping (Ref (@read_ref)) :=
  {| operation_headers := [];
     operation_cpp := Expr "*%arg(r)";
     operation_contract :=
       PureOperation
         [{| argument_name := "r"; argument_use := Read |}]
         ReturnValue
         [ReadsComponent {| path_argument := "r"; path_components := ["contents"] |}] |}%pstring.

(** [write_ref] assigns through the writable view, invalidating borrows of
    the old contents. *)
#[global] Instance write_ref_mapping : OperationMapping (Ref (@write_ref)) :=
  {| operation_headers := [];
     operation_cpp := Expr "*%arg(r) = %arg(a)";
     operation_contract :=
       EffectfulOperation
         [{| argument_name := "r"; argument_use := Write |};
          {| argument_name := "a"; argument_use := Take |}]
         ReturnValue
         [WritesComponent {| path_argument := "r"; path_components := ["contents"] |} (Some "a");
          InvalidatesElementBorrows {| path_argument := "r"; path_components := ["contents"] |}] |}%pstring.

(** An array is a [std::shared_ptr<std::vector<A>>], viewed as
    [std::span<const A>] or [std::span<A>] ([shared_array]). *)
#[global] Instance array_mapping (R : Refs) (A : Type) : TypeMapping (@array R A) :=
  shared_array vector_container A.

(** An array of [bool]s is a [std::shared_ptr<std::valarray<bool>>]: a
    [std::vector<bool>] packs its elements into bits, which no
    [std::span<bool>] can view.  More specific than [array_mapping], it is
    the one chosen for [array bool]. *)
#[global] Instance bool_array_mapping (R : Refs) : TypeMapping (@array R bool) :=
  shared_array valarray_container bool.

(** [new_array] and [empty_array] build the [std::vector] with
    [std::make_shared]. *)
#[global] Instance array_constructions (R : Refs) (A : Type) : CanonicalConstructions (@array R A) :=
  shared_array_constructions vector_container (Ref (@new_array)) (Ref (@empty_array)).

(** An array of [bool]s is built as the [std::valarray<bool>] it is. *)
#[global] Instance bool_array_constructions (R : Refs) : CanonicalConstructions (@array R bool) :=
  shared_array_constructions valarray_container (Ref (@new_array)) (Ref (@empty_array)).

(** An array used only through its views where it is created lives in a
    local [std::vector<A>], passed where a view is taken as it is: a
    callee's [std::span] converts from it ([local_array]). *)
#[global] Instance array_local (R : Refs) (A : Type) : LocalStorage (@array R A) :=
  local_array vector_container (Ref (@new_array)) (Ref (@empty_array)).

(** A local array of [bool]s is a [std::valarray<bool>]. *)
#[global] Instance bool_array_local (R : Refs) : LocalStorage (@array R bool) :=
  local_array valarray_container (Ref (@new_array)) (Ref (@empty_array)).

(** [new_array] builds an array of [n] copies of [def], as the array's
    type constructs it ([new_shared_array]). *)
#[global] Instance new_array_mapping : OperationMapping (Ref (@new_array)) := new_shared_array.

(** [empty_array] builds an array of no element ([empty_shared_array]). *)
#[global] Instance empty_array_mapping : OperationMapping (Ref (@empty_array)) := empty_shared_array.

(** [array_length] is the size of the read view ([array_size]). *)
#[global] Instance array_length_mapping : OperationMapping (Ref (@array_length)) := array_size.

(** [read_array] is an unchecked index into the read view,
    [std::span<const A>]. *)
#[global] Instance read_array_mapping : OperationMapping (Ref (@read_array)) :=
  {| operation_headers := ["span"];
     operation_cpp := Structured (Index (Arg "arr") (Arg "i"));
     operation_contract :=
       PureOperation
         [{| argument_name := "arr"; argument_use := Read |};
          {| argument_name := "i"; argument_use := Read |}]
         ReturnValue
         [ReadsComponent {| path_argument := "arr"; path_components := ["contents"] |}] |}%pstring.

(** [write_array] assigns through the writable view, [std::span<A>].
    Writing an element does not reallocate the storage: it invalidates
    borrows of the old element, not views of the array. *)
#[global] Instance write_array_mapping : OperationMapping (Ref (@write_array)) :=
  {| operation_headers := ["span"];
     operation_cpp := Statements [Assign (Index (Arg "arr") (Arg "i")) (Arg "v")];
     operation_contract :=
       EffectfulOperation
         [{| argument_name := "arr"; argument_use := Write |};
          {| argument_name := "i"; argument_use := Read |};
          {| argument_name := "v"; argument_use := Take |}]
         ReturnValue
         [WritesComponent {| path_argument := "arr"; path_components := ["contents"] |} (Some "v");
          InvalidatesElementBorrows {| path_argument := "arr"; path_components := ["contents"] |}] |}%pstring.

Crane Extraction Implicit swap_array [R].

(** [swap_array] is one [std::swap] in the writable view, [std::span<A>],
    rather than the two reads and two writes of its definition. *)
#[global] Instance swap_array_mapping : OperationMapping (Ref (@swap_array)) :=
  {| operation_headers := ["span"; "utility"];
     operation_cpp := Structured (Call "std::swap" [] [(Index (Arg "arr") (Arg "i")); (Index (Arg "arr") (Arg "j"))]);
     operation_contract :=
       EffectfulOperation
         [{| argument_name := "arr"; argument_use := Write |};
          {| argument_name := "i"; argument_use := Read |};
          {| argument_name := "j"; argument_use := Read |}]
         ReturnValue
         [WritesComponent {| path_argument := "arr"; path_components := ["contents"] |} None;
          InvalidatesElementBorrows {| path_argument := "arr"; path_components := ["contents"] |}] |}%pstring.
