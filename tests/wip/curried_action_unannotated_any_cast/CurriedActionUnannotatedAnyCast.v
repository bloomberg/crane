(** Crane bug (from qedb, Parser/Symbols.v [at_type]; Crane 78af7e97e):
    Expected: extracts, compiles, [result] is true.
    Actual: see the .t.cpp's report. An action is written against the
    type-level fixpoint [curried ys R] (one argument per symbol of
    [ys], each of a type computed from the symbol) and stored, through
    [uncurry], in a sigma entry keyed by [ys]. qedb elaborates every
    action under [@id T f] with [T] computed by [simpl] ([at_type]);
    without that, [uncurry]'s cast of an action to
    [crane::fn<crane::obj(crane::obj)>] throws std::bad_any_cast on
    every statement. Here: [e1]'s action is extracted as
    [crane_erase_fn([](const Nat &, const Nat &) {...})], a two-argument
    typed lambda, and [uncurry] reads it with
    [crane::any_cast<crane::fn<crane::obj(crane::obj)>>]: the test
    aborts with std::bad_any_cast. *)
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
