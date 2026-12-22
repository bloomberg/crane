(** Crane bug: the program compiles, then ends in an uncaught
    [std::bad_any_cast].  No flag is needed.  [choose] is polymorphic and
    becomes a member function of [e]; at [list nat] it returns a
    [List<uint64_t>].  A [match] on the call casts it from a box it is not in:
      List<uint64_t>(crane::any_cast<List<crane::obj>>(
          x.template choose<List<uint64_t>>(l, ..)))
    Bound by the callee as an argument ([List.length (choose ..)]), or at
    [option nat] or a pair, the call is not cast and is right.  The type [d]
    must come first: without it [choose] is a function outside [e], and the
    match is right.
    Found by cranefuzz round 55 (FZ_ADT).
    Expected: runs; [t_first = 1], [t_in_function = 7], [t_length = 2]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module MethodPolyResultMatchedAsList.
Inductive d : Type := K0 : nat -> d.
Inductive e : Type := E : e | F : nat -> e.

Definition choose {A : Type} (x : e) (a b : A) : A :=
  match x with E => a | F _ => b end.

Definition first (x : e) (l : list nat) : nat :=
  match choose x l [3] with [] => 0 | n :: _ => n end.

Definition t_length : nat := List.length (choose E [1; 2] [3]).
Definition t_first : nat :=
  match choose (F 3) [4] [1; 2] with [] => 0 | n :: _ => n end.
Definition t_in_function : nat := first E [7; 8].
End MethodPolyResultMatchedAsList.

Crane Extraction "method_poly_result_matched_as_list" MethodPolyResultMatchedAsList.
