(** Crane bug, found reverting qedb's workaround for pair_ternary_gmp:
    under [Mapping.ZGMP], an [if] whose branches are different GMP
    arithmetic, used as an argument rather than returned, extracted to a
    C++ conditional between two expression template types, which clang
    rejects: [incompatible operand types], in [std::make_pair(a, c ? (a +
    b) : (a - b))] and [a * (c ? (a + b) : (a - b))].  A choice whose
    branches may be such proxies now converts each to the value's type,
    [c ? mpz_class(a + b) : mpz_class(a - b)]. *)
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
