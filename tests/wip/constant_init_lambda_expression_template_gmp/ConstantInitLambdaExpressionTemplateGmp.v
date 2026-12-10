(** Crane bug: under [Mapping.NatGMP], a constant whose value is
    arithmetic on an inlined local fix is initialised by a lambda with no
    declared return type:
      static inline const mpz_class t = []() {
        return [&]() { ...; return go(...); }() * (3_mpz);
      }();
    The lambda returns GMP's product expression template, which refers to
    the temporaries [go(...)] and [3_mpz], destroyed when it returns, and
    the constant is built from freed memory: [a] printed empty and [b]
    came out 2 instead of 14 (round 47 seed 47002: 99136 for 0).  The
    constant-initialiser sibling of [lambda_returns_expression_template_gmp]
    (fixed for other lambdas) and [lambda_negative_literal_gmp].
    Found by cranefuzz (round 47, FZ_GMP mode, seeds 47001-47004: four
    value mismatches).
    Expected: [a = 21], [b = 14]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatGMP.
From Stdlib Require Import List.
Import ListNotations.

Module ConstantInitLambdaExpressionTemplateGmp.
Definition a : nat :=
  (let fix go (l : list bool) {struct l} : nat :=
     match l with [] => 7 | _ :: r => go r end in go []) * 3.

Definition b : nat :=
  (let fix go (l : list bool) {struct l} : nat :=
     match l with [] => 7 | _ :: r => go r end in go [])
  + (let fix go (l : list bool) {struct l} : nat :=
       match l with [] => 7 | _ :: r => go r end in go [true]).
End ConstantInitLambdaExpressionTemplateGmp.

Crane Extraction "constant_init_lambda_expression_template_gmp" ConstantInitLambdaExpressionTemplateGmp.
