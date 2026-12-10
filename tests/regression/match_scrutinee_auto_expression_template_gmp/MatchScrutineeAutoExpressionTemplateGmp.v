(** Under [Mapping.NatGMP], a [match] on [nat] arithmetic bound its
    scrutinee as [auto _cs = a * (3_mpz);].  [auto] kept GMP's expression
    template, which refers to the temporary [3_mpz], dead at the end of the
    declaration; [_cs <= 0] and [_cs - 1] then read freed memory: [f 4]
    came out 50 instead of 10 and [s] took the wrong branch.  The cached
    scrutinee is now declared at the value's type when it is a mapping's
    text computing a plain value: [mpz_class _cs = a * (3_mpz);].  The
    scrutinee sibling of [auto_expression_template_gmp].
    Found by cranefuzz (round 47, FZ_GMP SAN mode, seed 47003). *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatGMP.

Module MatchScrutineeAutoExpressionTemplateGmp.
Definition f (a : nat) : nat :=
  match a * 3 with O => 100 | S m => match m with O => 50 | S k => k end end.
Definition r : nat := f 4.

Definition s : nat :=
  match 8 + 0 with O => 1 | S m => match m with O => 1 | S _ => 2 end end.
End MatchScrutineeAutoExpressionTemplateGmp.

Crane Extraction "match_scrutinee_auto_expression_template_gmp" MatchScrutineeAutoExpressionTemplateGmp.
