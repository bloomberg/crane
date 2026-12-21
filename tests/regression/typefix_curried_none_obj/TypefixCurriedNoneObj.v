(** Regression (from qedb's verified SQL parser): a lambda whose type is a
    type-level fixpoint ([curried ys R], computed by recursion on [ys]) is
    built boxed, and it builds [Trim None a], where [Trim]'s first field is
    [option expr].  A field the declaration writes at a closed type is built
    at that type, not at the erased shape the enclosing box asks for, so
    the [None] is [std::optional<expr>()] and [test] is 10. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module TypefixCurriedNoneObj.

Inductive expr : Type := Lit (n : nat) | Trim (c : option expr) (a : expr).

Inductive sym : Type := A | B.
Definition semty (s : sym) : Type := match s with A => nat | B => expr end.

Fixpoint curried (ys : list sym) (R : Type) : Type :=
  match ys with
  | [] => R
  | y :: ys' => semty y -> curried ys' R
  end.

Fixpoint apply2 (ys : list sym) : curried ys expr -> expr :=
  match ys with
  | [] => fun r => r
  | A :: ys' => fun f => apply2 ys' (f 1)
  | B :: ys' => fun f => apply2 ys' (f (Lit 2))
  end.

Definition act : curried [A; B] expr := fun _ a => Trim None a.

Definition size (e : expr) : nat := match e with Lit n => n | Trim None a => 10 | Trim (Some _) _ => 20 end.
Definition test : nat := size (apply2 [A; B] act).

End TypefixCurriedNoneObj.

Crane Extraction "typefix_curried_none_obj" TypefixCurriedNoneObj.
