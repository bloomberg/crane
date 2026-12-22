(** Crane bug: compile error, "cannot initialize a variable of type 'uint64_t'
    with an lvalue of type 'uint64_t ()'".  A non-tail recursive call sits in
    one branch of a match and a class constant in another.  Under [Loopify]
    the branch binds the constant without calling the instance's function:
      uint64_t dft0 = dft_nat::dft;
    A member function needs no flag for this.  Without a recursive call in the
    match, it compiles.
    Found by cranefuzz round 56 (FZ_MORE).
    Expected: compiles; [t = 8]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.
Module LoopifyClassConstantBranch.
Class Dft (A : Type) : Type := { ob : A -> nat; dft : A }.
#[export] Instance dft_nat : Dft nat := {| ob := S; dft := 4 |}.

Fixpoint f (n : nat) (l : list nat) : nat :=
  match n with
  | O => 9
  | S m => (match l with [] => dft | _ :: r => f m r end) * n
  end.

Definition t : nat := f 2 [1].
End LoopifyClassConstantBranch.

Crane Extraction "loopify_class_constant_branch" LoopifyClassConstantBranch.
