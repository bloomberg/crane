#include "auto_expression_template_gmp.h"

mpz_class AutoExpressionTemplateGmp::top(const List<mpz_class> &l) {
  return l.template fold_left<mpz_class>(
      [](const mpz_class &acc, const mpz_class &x) -> mpz_class {
        mpz_class add1 = x + (1_mpz);
        return acc >= add1 ? acc : add1;
      },
      (0_mpz));
}
