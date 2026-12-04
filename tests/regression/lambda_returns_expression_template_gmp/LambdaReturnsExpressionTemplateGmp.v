(** Under [Mapping.ZGMP] the folded lambda in [total] was [[](const
    List<mpz_class> &l, const mpz_class &w) { return mpz_class(l.length())
    + w; }], with no declared return type, so it returned GMP's expression
    template, which referred to the temporary [mpz_class(l.length())]
    destroyed when the lambda returned: [m] came out 12246729888 at -O0 and
    6 at -O2.  Found by qedb's differential tests (join column positions
    came out wrong); the lambda-return sibling of
    [auto_expression_template_gmp].  A lambda returning a mapping's text
    that computes a plain value (an operation's [ReturnValue], or a
    constructor's build, as [NatGMP]'s [S]) of a type whose copies
    duplicate the value ([mpz_class], [std::string]) is now declared at
    the value's type.  The other definitions are the same deduction reached otherwise:
    a lambda given to [map], to a function of this module, an
    eta-expanded partial application, a constructor passed as a function,
    and the [NGMP] and [NatGMP] operations. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.ZGMP Mapping.NGMP Mapping.NatGMP.
From Stdlib Require Import ZArith NArith List.
Import ListNotations.

Module LambdaReturnsExpressionTemplateGmp.

Definition total (ls : list (list Z)) : Z :=
  fold_right (fun l w => Z.add (Z.of_nat (length l)) w) 0%Z ls.
Definition m : Z := total [[1%Z; 2%Z]; [1%Z; 2%Z]].

Definition bumped (ns : list nat) : list Z :=
  map (fun n => Z.add (Z.of_nat n) 1%Z) ns.
Definition bumped_sum : Z := fold_left Z.add (bumped [3; 4]) 0%Z.

Definition plus1 (l : list Z) : list Z := map (Z.add 1%Z) l.
Definition plus1_sum : Z := fold_left Z.add (plus1 [3%Z; 4%Z]) 0%Z.

Definition compose (f : nat -> Z) (n : nat) : Z := Z.add (f n) 1%Z.
Definition viaf (n : nat) : Z :=
  compose (fun k => Z.add (Z.of_nat k) (Z.of_nat k)) n.

Definition ntotal (ls : list (list N)) : N :=
  fold_right (fun l w => N.add (N.of_nat (length l)) w) 0%N ls.
Definition nm : N := ntotal [[1%N; 2%N; 3%N]; [1%N]].

Definition succs (ns : list nat) : list nat := map S ns.
Definition succs_sum : nat := fold_left Nat.add (succs [3; 4]) 0.

Definition nattotal (ls : list (list nat)) : nat :=
  fold_right (fun l w => S (length l + w)) 0 ls.
Definition natm : nat := nattotal [[1; 2]; [1; 2; 3]].

End LambdaReturnsExpressionTemplateGmp.

Crane Extraction "lambda_returns_expression_template_gmp" LambdaReturnsExpressionTemplateGmp.
