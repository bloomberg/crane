(** Crane bug, found reverting qedb's workaround for pair_ternary_gmp
    (Crane db005940c): under [Mapping.ZGMP], an [if] whose branches are
    different GMP arithmetic, used as an argument rather than returned,
    still extracts to a C++ conditional between two expression template
    types, which clang rejects: [incompatible operand types].  Both
    [std::make_pair(a, c ? (a + b) : (a - b))] in [f] and
    [a * (c ? (a + b) : (a - b))] in [g] fail.  Expected: the branches
    converted to [mpz_class] (or the conditional hoisted), as the
    returned case in pair_ternary_gmp now is. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.ZGMP.
From Stdlib Require Import ZArith.

Module TernaryOperandGmp.

Definition f (c : bool) (a b : Z) : Z * Z := (a, if c then Z.add a b else Z.sub a b).
Definition g (c : bool) (a b : Z) : Z := Z.mul a (if c then Z.add a b else Z.sub a b).
Definition m : Z := snd (f false 1%Z 2%Z).
Definition n : Z := g true 2%Z 3%Z.

End TernaryOperandGmp.

Crane Extraction "ternary_operand_gmp" TernaryOperandGmp.
