(** A [let] binds an instance that takes another instance, and the body uses
    it as a dictionary.  A class is a C++ concept and an instance a struct,
    which no variable holds, so each use names [dft_opt<dft_nat, uint64_t>]
    itself.
    Expected: [t = 7]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module LetBoundParametricInstance.
Class Dft (A : Type) : Type := { ob : A -> nat; dft : A }.
#[export] Instance dft_nat : Dft nat := {| ob := S; dft := 4 |}.
#[export] Instance dft_opt {A : Type} `{Dft A} : Dft (option A) :=
  {| ob := fun o => match o with Some x => ob x | None => 0 end;
     dft := Some dft |}.

Definition f (n : nat) : nat :=
  let h := dft_opt in @ob (option nat) h (Some n) + @ob (option nat) h dft.

Definition t : nat := f 1.
End LetBoundParametricInstance.

Crane Extraction "let_bound_parametric_instance" LetBoundParametricInstance.
