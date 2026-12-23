(** [choose], polymorphic in a type of its own, becomes a member function of
    [e] with a template parameter for it: at [list nat] it returns a
    [List<uint64_t>], no box, and a [match] on the call reads it as it is.
    Found by cranefuzz.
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
