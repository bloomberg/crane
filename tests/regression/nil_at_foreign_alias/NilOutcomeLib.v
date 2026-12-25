(** The inductive of [NilAtForeignAlias.v], a constructor of which takes a
    list at an alias of another library. *)
From Stdlib Require Import Lists.List.
From CraneTestsRegression.nil_at_foreign_alias Require Import NilAliasLib.

Inductive outcome (S : Type) :=
| Done : list label -> S -> outcome S
| Stopped : S -> outcome S.
Arguments Done {S}.
