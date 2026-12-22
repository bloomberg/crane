(** Crane bug: compile error, "no template named 'Dft'".  A [let] binds an
    instance that takes another instance, and the body uses it as a dictionary.
    The class is a C++ concept, and Crane declares a local of that type,
    initialised with the instance's struct template:
      Dft<..> h = dft_opt<dft_nat, uint64_t>;
    The fuzzer's program has no such [let]: there, inlining makes it, from one
    dictionary passed to two nested calls.  With the plain instance [dft_nat]
    in the [let], it compiles.
    Found by cranefuzz round 56 (FZ_MORE, FZ_SEP).
    Expected: compiles; [t = 7]. *)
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
