(** Crane bug (Ephyra round 40, pre-existing): under [Mapping.DequeList], a
    list literal whose elements are functions returning a type alias that
    hides an arrow ([st A := nat -> A * nat]).  The deque is built at the
    flattened element type, [std::deque<fn<pair(nat, nat)>>], while
    [nth_or] is instantiated at the curried one, [fn<st<nat>(nat)>]
    (clang: no matching function for call to 'nth_or'; no viable conversion
    from the lambda to 'const st<uint64_t>').  The empty literal is written
    at the right type, but the CRANE_CHECK_IR typed-fit check sees the same
    flattened type and fails extraction.  Without DequeList it works.  The
    same holds for any typed mapping's constructor: a test-local [maybe]
    mapped to [std::optional] built [std::optional<fn<st<bool>(big7)>>{f}]
    from a flat lambda (no matching constructor), and [None] at that type
    failed the typed-fit check.  Expected: [t = 2]. *)
From Crane Require Import Mapping.NatInt Mapping.DequeList.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Module DequeAliasFunctionElements.
Definition st (A : Type) : Type := nat -> A * nat.
Definition sret {A : Type} (a : A) : st A := fun s => (a, s).
Definition nth_or {A : Type} (l : list A) (n : nat) (d : A) : A := nth n l d.
Definition h : st nat := nth_or [fun _ : nat => sret 1; fun _ : nat => sret 2] 1 (fun _ : nat => sret 3) 0.
Definition t : nat := fst (h 5).
End DequeAliasFunctionElements.
Crane Extraction "deque_alias_function_elements" DequeAliasFunctionElements.
