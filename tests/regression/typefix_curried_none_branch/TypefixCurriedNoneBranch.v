(** Regression (from qedb's verified SQL parser): a lambda whose type is a
    type-level fixpoint ([curried ys R], [R = option nat]) returns [None] in
    one match branch and a call returning [option nat] in the other.  The
    lambda's type is a box, which says nothing about what the lambda
    returns, so its body is built at its own closed codomain: the [None] is
    [std::optional<uint64_t>()], matching the other branch.  The boxed
    argument [Some (inr true)], built at [Sum<List<crane::obj>, crane::obj>]
    inside a [std::optional<crane::obj>], is read back at the lambda's
    concrete parameter type.  The branch-result variant of
    typefix_curried_none_obj.  [test] is 1. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.
Module TypefixCurriedNoneBranch.
Inductive sym : Type := A | B.
Definition semty (s : sym) : Type := match s with A => nat | B => option (list nat + bool) end.
Fixpoint curried (ys : list sym) (R : Type) : Type :=
  match ys with [] => R | y :: ys' => semty y -> curried ys' R end.
Fixpoint apply2 (ys : list sym) (R : Type) : curried ys R -> R :=
  match ys with
  | [] => fun r => r
  | A :: ys' => fun f => apply2 ys' R (f 3)
  | B :: ys' => fun f => apply2 ys' R (f (Some (inr true)))
  end.
Definition check (b : bool) (n : nat) : option nat := if b then None else Some n.
Definition act : curried [A; B] (option nat) :=
  fun e r => match r with Some (inr _) => check (Nat.eqb e 3) 7 | _ => None end.
Definition test : nat := match apply2 [A; B] (option nat) act with None => 1 | Some n => n end.
End TypefixCurriedNoneBranch.
Crane Extraction "typefix_curried_none_branch" TypefixCurriedNoneBranch.
