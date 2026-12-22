(** Under [Loopify], a non-tail recursive call in one branch of a match and a
    class constant, [dft], in another.  The constant is read by calling the
    instance's function, [dft_nat::dft()], also where the match's
    continuation is copied into its branches.
    Expected: [t = 8]. *)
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
