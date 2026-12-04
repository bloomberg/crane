(** Crane bug, found by qedb's differential tests (join column positions
    came out wrong), the lambda-return sibling of
    [auto_expression_template_gmp]: under [Mapping.ZGMP] the folded lambda
    is [[](const List<mpz_class> &l, const mpz_class &w) { return
    mpz_class(l.length()) + w; }], with no declared return type, so it
    returns GMP's expression template, which refers to the temporary
    [mpz_class(l.length())] destroyed when the lambda returns.  [m] comes
    out 12246729888 at -O0 and 6 at -O2.  Expected: [m = 4].  Present at
    d708dc4a4. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.ZGMP.
From Stdlib Require Import ZArith List.
Import ListNotations.

Module LambdaReturnsExpressionTemplateGmp.

Definition total (ls : list (list Z)) : Z :=
  fold_right (fun l w => Z.add (Z.of_nat (length l)) w) 0%Z ls.
Definition m : Z := total [[1%Z; 2%Z]; [1%Z; 2%Z]].

End LambdaReturnsExpressionTemplateGmp.

Crane Extraction "lambda_returns_expression_template_gmp" LambdaReturnsExpressionTemplateGmp.
