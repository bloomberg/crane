(** Under [Mapping.ZGMP], an argument [Z.max] splices twice is bound to a
    local first; the argument is [Z.add x 1], whose text [x + (1_mpz)] is a
    GMP expression template referring to the temporary [1_mpz].  The local
    names [mpz_class]: an [auto] one kept the expression template, read the
    temporary after it died, and [m] came out 7.  Found by differential
    testing of qedb. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.ZGMP.
From Stdlib Require Import ZArith List.
Import ListNotations.

Module AutoExpressionTemplateGmp.

Definition top (l : list Z) : Z :=
  fold_left (fun acc x => Z.max acc (Z.add x 1)) l 0%Z.
Definition m : Z := top [5%Z; 7%Z; 3%Z].

End AutoExpressionTemplateGmp.

Crane Extraction "auto_expression_template_gmp" AutoExpressionTemplateGmp.
