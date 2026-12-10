(** Under [Mapping.NatGMP], a constant whose value is arithmetic on an
    inlined local fix is initialised by a lambda, which captures nothing,
    around the initialiser.  It had no declared return type:
      static inline const mpz_class a = []() {
        return [&]() { ...; return go(...); }() * (3_mpz);
      }();
    so it returned GMP's product expression template, which refers to the
    temporaries [go(...)] and [3_mpz], destroyed when it returns: [a]
    printed empty and [b] came out 2 instead of 14.  Where the initialiser
    may be a proxy of a value, the lambda is now declared at the
    variable's type, [[]() -> mpz_class].  The constant-initialiser
    sibling of [lambda_returns_expression_template_gmp].
    Found by cranefuzz (round 47, FZ_GMP mode, seeds 47001-47004). *)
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
