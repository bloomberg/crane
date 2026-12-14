(** Crane bug (found by qedb's verified SQL parser, Crane ab560bf92).
    [@id T f] where [f] destructures a pair with [let '(a, b) := i in]
    and returns a partial application ([plain (a + b)], a function)
    stops the extraction with an anomaly. Without [@id], with [fst]/[snd]
    instead of the [let], or with a non-function result, it extracts.
    Expected: extracts and compiles; [test] is 7.
    Actual: Anomaly "Crane (static projections): a node is translated
    where Core planned nothing for it."
    In qedb, [@id T] is how a grammar action gets its computed type
    (Parser/Symbols.v [at_type], the workaround for
    tests/wip/typefix_curried_none_obj), and Parser/Changes.v's INSERT
    action destructures its triple this way. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.

Module IdLetPairPartialStaticProj.

Definition plain (o : nat) : nat -> nat := fun _ => o.

Definition act : nat * nat -> nat -> nat :=
  @id (nat * nat -> nat -> nat) (fun i => let '(a, b) := i in plain (a + b)).

Definition test : nat := act (1, 6) 0.

End IdLetPairPartialStaticProj.

Crane Extraction "id_let_pair_partial_static_proj" IdLetPairPartialStaticProj.
