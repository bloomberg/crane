(** Global arrays: every array operation of [ST], in programs written for
    [ST.run_global] and extracted to direct accesses on a [std::vector]. *)
From Stdlib Require Import Arith.PeanoNat List PrimString.
From ITree Require Import ITree Events.Exception.
From Crane Require Monads.ST.
From Crane Require Import
  Extraction
  Mapping.NatInt
  Mapping.Std
  Monads.Error
  Monads.ITree
.
Import ListNotations.
Import Monads.
Local Open Scope monad_scope.

Module Programs.

Section Programs.

(** The programs are polymorphic in [R], as [ST.run_global] requires. *)
Context {R : ST.Refs}.

(** Every value is a [nat].  A notation, so that [V 0] reduces to [nat]
    where Crane reads the types. *)
Notation V := (fun _ : nat => nat).

(** The program's effects: the store of [nat]s, and errors. *)
Notation E0 := (ST.Event R V +' exceptE Err).

(** An array of [nat]s. *)
Definition nat_array : Type := ST.array nat.

(** Write [i * i] into each of the first [k] cells, last first. *)
Fixpoint fill_squares (arr : nat_array) (k : nat) : itree E0 unit :=
  match k with
  | O => Ret tt
  | S k' => ST.write_array arr k' (k' * k');; fill_squares arr k'
  end.

(** The squares below [n], built in a fresh array. *)
Definition squares (n : nat) : itree E0 (list nat) :=
  arr <- ST.new_array n 0;;
  fill_squares arr n;;
  ST.array_to_list arr.

(** The sum of the first [k] cells of [arr], read one at a time. *)
Fixpoint sum_cells (arr : nat_array) (k : nat) (acc : nat) : itree E0 nat :=
  match k with
  | O => Ret acc
  | S k' => x <- ST.read_array arr k';; sum_cells arr k' (acc + x)
  end.

(** The sum of [xs], through an array made from it. *)
Definition sum_list (xs : list nat) : itree E0 nat :=
  arr <- ST.array_of_list xs;;
  sum_cells arr (List.length xs) 0.

(** [xs] with its first and last elements exchanged in an array. *)
Definition swap_ends (xs : list nat) : itree E0 (list nat) :=
  arr <- ST.array_of_list xs;;
  ST.swap_array arr 0 (List.length xs - 1);;
  ST.array_to_list arr.

(** A written cell reads back the new value, its neighbours the default. *)
Definition write_then_read : itree E0 (nat * nat) :=
  arr <- ST.new_array 3 7;;
  ST.write_array arr 1 42;;
  a <- ST.read_array arr 1;;
  b <- ST.read_array arr 2;;
  Ret (a, b).

(** Arrays and references share the store: a reference made after an array
    reads back its own value. *)
Definition array_then_ref : itree E0 nat :=
  arr <- ST.new_array 2 1;;
  r <- ST.new_ref 5;;
  ST.write_array arr 0 9;;
  x <- ST.read_ref r;;
  y <- ST.read_array arr 0;;
  Ret (x + y).

End Programs.

End Programs.

(** In the model: [squares 5], run by [ST.run_global]. *)
Example squares_model :
  burn 100 (ST.run_global (fun R => Programs.squares (R := R) 5))
  = Ret [0; 1; 4; 9; 16].
Proof. vm_compute. reflexivity. Qed.

(** In the model: [array_then_ref]. *)
Example array_then_ref_model :
  burn 100 (ST.run_global (fun R => Programs.array_then_ref (R := R))) = Ret 14.
Proof. vm_compute. reflexivity. Qed.

Module GlobalArrays.
  (** [Programs.squares] at the C++ references. *)
  Definition squares := @Programs.squares ST.cpp_refs.
  (** [Programs.sum_list] at the C++ references. *)
  Definition sum_list := @Programs.sum_list ST.cpp_refs.
  (** [Programs.swap_ends] at the C++ references. *)
  Definition swap_ends := @Programs.swap_ends ST.cpp_refs.
  (** [Programs.write_then_read] at the C++ references. *)
  Definition write_then_read := @Programs.write_then_read ST.cpp_refs.
  (** [Programs.array_then_ref] at the C++ references. *)
  Definition array_then_ref := @Programs.array_then_ref ST.cpp_refs.
End GlobalArrays.

Crane Extraction "global_arrays" GlobalArrays.
