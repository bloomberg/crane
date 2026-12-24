From Crane Require Import Extraction.
From Crane Require Import Mapping.Std Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

(** [sumk] is tail recursive and loopifies into a loop that builds a chain of
    a hundred thousand continuations.  Each iteration must share the chain
    (a [crane::fn] copy is a reference-count increment), not copy it: a
    by-value [std::function] copied into the next capture once recursed a
    hundred thousand deep and overflowed the stack.  Destroying the chain is
    iterative too.

    Calling the chain, [k 0], runs a hundred thousand closures, each
    tail-calling the next ([fun s => k (x + s)]).  C++ does not guarantee
    those tail calls are eliminated: at [-O0] each level costs some 200
    bytes of stack, and about 40000 levels exhaust the default 8 MB stack.
    A deep continuation chain needs an optimised build, so this test's dune
    rule compiles it at [-O1] (docs/Reference-Manual.md, [Set Crane
    Loopify]). *)

Module CpsContinuationCopy.

  Fixpoint sumk (l : list nat) (k : nat -> nat) : nat :=
    match l with
    | [] => k 0
    | x :: r => sumk r (fun s => k (x + s))
    end.

  Definition run : nat := sumk (List.seq 0 100000) (fun x => x).

End CpsContinuationCopy.

Set Crane Loopify.

Crane Extraction "cps_continuation_copy" CpsContinuationCopy.
