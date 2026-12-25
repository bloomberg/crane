(** Regression, three libraries under [Crane Separate Extraction]: the alias
    [label] in one, the constructor [Done], whose argument is a [list label],
    in a second, and here [Done] applied to the empty list, which is written
    at that argument type. Nothing else in this unit names [label], so its
    name was never planned and extraction stopped with

      Anomaly "Crane: a declaration names the type head of
      ...NilAliasLib.label, which resolving it did not ask for."

    Fixed by planning the names of the argument types of a constructor a term
    applies, as of one a pattern matches (Files.plan_referenced_names). *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.
From Stdlib Require Import Lists.List.
From CraneTestsRegression.nil_at_foreign_alias Require Import NilOutcomeLib.
Import ListNotations.

Definition finish (n : nat) : outcome nat := Done [] n.

Crane Separate Extraction finish.
