(** Regression (found by qedb's verified SQL parser): [@id T f] where [f]
    destructures a pair with [let '(a, b) := i in] and returns a partial
    application ([plain (a + b)], a function).  The lambda is eta-expanded
    to the arity of [T], and the binders it gains were pushed into the
    match's one branch by the spine, which extended the planned call of
    [plain] in place; emission then met a call of two arguments where Core
    planned one, an anomaly about static projections.  The eta-expansion
    now applies the branch itself, so the extended call is a new use.
    [test] is 7. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.

Module IdLetPairPartialStaticProj.

Definition plain (o : nat) : nat -> nat := fun _ => o.

Definition act : nat * nat -> nat -> nat :=
  @id (nat * nat -> nat -> nat) (fun i => let '(a, b) := i in plain (a + b)).

Definition test : nat := act (1, 6) 0.

End IdLetPairPartialStaticProj.

Crane Extraction "id_let_pair_partial_static_proj" IdLetPairPartialStaticProj.
