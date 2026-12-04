(** Crane bug, found moving qedb's backend onto its own IR: [prefixed k l1]
    is a [consumer], a two-argument function type, written as a one-argument
    lambda [fun l2 => k (l1 ++ l2)].  The C++ lambda takes one argument and
    calls [k(l1.app(std::move(l2)))], so [k] gets one of its two arguments:
    [error: no matching function for call to object of type 'const
    crane::fn<unsigned long long (List<unsigned long long>, unsigned long
    long)>'], and the lambda does not convert to [consumer].  Eta-expanding
    by hand ([fun l2 n => k (l1 ++ l2) n]) compiles.  Expected: [m = 6].
    Present at d708dc4a4. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module PartialArgumentInLambda.

Definition consumer := list nat -> nat -> nat.
Definition prefixed (k : consumer) (l1 : list nat) : consumer := fun l2 => k (l1 ++ l2).
Definition sum_with (l : list nat) (n : nat) : nat := fold_left Nat.add l n.
Definition m : nat := prefixed sum_with [1] [2] 3.

End PartialArgumentInLambda.

Crane Extraction "partial_argument_in_lambda" PartialArgumentInLambda.
