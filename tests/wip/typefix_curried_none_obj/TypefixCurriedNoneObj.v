(** Crane bug (found by qedb's verified SQL parser, Crane ab560bf92).
    A lambda whose type is a type-level fixpoint ([curried ys R],
    computed by recursion on [ys]) builds [Trim None a], where [Trim]'s
    first argument is [option expr]. The [None] is printed as
    [std::optional<crane::obj>()], not [std::optional<Expr>()], so the
    C++ does not compile ("no viable conversion from
    'optional<crane::obj>' to 'optional<Expr>'"). [Some c] likewise
    becomes [std::make_optional<crane::obj>(crane::obj(c))]. The same
    body under the type [semty B -> expr] extracts correctly.
    Expected: extracts and compiles; [test] is 10.
    Actual: clang error, no viable conversion from optional<crane::obj>.
    In qedb these are the grammar's curried semantic actions
    (Parser/Symbols.v [rule], e.g. Parser/Expressions.v's TRIM). *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.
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
