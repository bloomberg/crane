(** An action written against the type-level fixpoint [curried ys R] (one
    argument per symbol of [ys], each of a type computed from the symbol),
    without a type annotation (from qedb, Parser/Symbols.v, which used to
    need [at_type]), stored through [uncurry] in a sigma entry keyed by
    [ys], and run on the tuple [(2, (3, tt))].  The tuple's type
    [tuple [TNat; TNat]] is erased, so the pair goes into its box as
    [Prod<crane::obj, crane::obj>] with its second component, itself a
    pair, boxed in turn: the shape [uncurry], which unfolds [tuple] one
    level at a time, reads it at.  [result] is true. *)
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module CurriedActionUnannotatedAnyCast.

Inductive sym : Type := TNat | TBool.

Definition plain (s : sym) : Type := match s with TNat => nat | TBool => bool end.

Fixpoint curried (ys : list sym) (R : Type) : Type :=
  match ys with
  | [] => R
  | y :: ys' => plain y -> curried ys' R
  end.

Fixpoint tuple (ys : list sym) : Type :=
  match ys with
  | [] => unit
  | y :: ys' => (plain y * tuple ys')%type
  end.

Fixpoint uncurry (ys : list sym) (R : Type) : curried ys R -> tuple ys -> R :=
  match ys with
  | [] => fun r _ => r
  | y :: ys' => fun f vs => uncurry ys' R (f (fst vs)) (snd vs)
  end.

Definition entry : Type := {ys : list sym & tuple ys -> nat}.

Definition rule (ys : list sym) (f : curried ys nat) : entry :=
  @existT _ (fun ys => tuple ys -> nat) ys (fun vs => uncurry ys nat f vs).

(** Written without a type annotation, as qedb's grammar actions are. *)
Definition e1 : entry := rule [TNat; TNat] (fun a b => a + b).

Definition run (e : entry) : nat :=
  match e with
  | @existT _ _ [TNat; TNat] f => f (2, (3, tt))
  | _ => 0
  end.

Definition result : bool := Nat.eqb (run e1) 5.

End CurriedActionUnannotatedAnyCast.

Crane Extraction "curried_action_unannotated_any_cast" CurriedActionUnannotatedAnyCast.
