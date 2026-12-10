(** Under [Mapping.ZGMP], a lambda whose body is a negative [Z] literal
    was [[](const mpz_class &) { return (-19_mpz); }], with no declared
    return type.  [-19_mpz] is GMP's negation expression template over the
    temporary [19_mpz], destroyed when the lambda returns, so the value
    read through the [crane::fn] was garbage ([t] came out 6133608272
    instead of 19); a lambda returning [0_mpz] on one path and [(-1_mpz)]
    on another did not compile ("return type must match previous return
    type").  A negative numeral of a mapped type whose copies duplicate
    the value now counts as a proxy of it, so such a lambda is declared at
    the value's type, [-> mpz_class], also where the body's Core type is
    not known.  The negative-literal sibling of
    [lambda_returns_expression_template_gmp].
    Found by cranefuzz (round 46, FZ_GMP mode, seeds 46001-46003). *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatGMP Mapping.ZGMP.
From Stdlib Require Import ZArith.

Module LambdaNegativeLiteralGmp.
Definition t : nat := (fun w : nat -> Z => Z.to_nat (Z.abs (w 0))) (fun _ : nat => (-19)%Z).
Definition u : nat := (fun w : nat -> Z => Z.to_nat (Z.abs (w 0)) + Z.to_nat (Z.abs (w 1))) (fun _ : nat => (-19)%Z).
Definition w : Z :=
  (fun l : list nat => match l with nil => 0%Z | cons _ nil => 0%Z | _ => (-1)%Z end) (cons 1 (cons 2 nil)).
End LambdaNegativeLiteralGmp.

Crane Extraction "lambda_negative_literal_gmp" LambdaNegativeLiteralGmp.
