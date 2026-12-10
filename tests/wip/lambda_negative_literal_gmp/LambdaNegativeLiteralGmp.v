(** Crane bug: under [Mapping.ZGMP], a lambda whose body is a negative [Z]
    literal is [[](const mpz_class &) { return (-19_mpz); }], with no
    declared return type.  [-19_mpz] is GMP's negation expression template
    over the temporary [19_mpz], which is destroyed when the lambda
    returns, so the value read through the [crane::fn] is garbage: [t] came
    out 6133608272 instead of 19.  The negative-literal sibling of
    [lambda_returns_expression_template_gmp] (fixed): a lambda returning a
    mapping's text that computes a plain value should be declared at the
    value's type.
    Found by cranefuzz (round 46, FZ_GMP mode, seed 46001: rocq 78, cpp
    8869).
    The same root breaks a lambda that returns [0_mpz] on one path and
    [(-1_mpz)] on another: "return type must match previous return type
    when lambda expression has unspecified explicit return type" ([w],
    round 46 seeds 46002/46003, also inside [std::make_pair]).
    Expected: compiles; [t = 19], [u = 38], [w = -1]. *)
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
