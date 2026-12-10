#include "match_scrutinee_auto_expression_template_gmp.h"

mpz_class MatchScrutineeAutoExpressionTemplateGmp::f(const mpz_class &a) {
  mpz_class _cs = a * (3_mpz);
  if (_cs <= 0) {
    return (100_mpz);
  }
  mpz_class m = _cs - 1;
  if (m <= 0) {
    return (50_mpz);
  }
  return m - 1;
}
