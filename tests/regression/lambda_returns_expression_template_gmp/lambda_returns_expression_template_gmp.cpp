#include "lambda_returns_expression_template_gmp.h"

mpz_class
LambdaReturnsExpressionTemplateGmp::total(const List<List<mpz_class>> &ls) {
  return ls.template fold_right<mpz_class>(
      [](const List<mpz_class> &l, const mpz_class &w) -> mpz_class {
        return mpz_class(l.length()) + w;
      },
      (0_mpz));
}

List<mpz_class>
LambdaReturnsExpressionTemplateGmp::bumped(const List<mpz_class> &ns) {
  return ns.template map<mpz_class>(
      [](const mpz_class &n) -> mpz_class { return mpz_class(n) + (1_mpz); });
}

List<mpz_class>
LambdaReturnsExpressionTemplateGmp::plus1(const List<mpz_class> &l) {
  return l.template map<mpz_class>(
      [](mpz_class _x0) -> mpz_class { return (1_mpz) + _x0; });
}

mpz_class LambdaReturnsExpressionTemplateGmp::viaf(const mpz_class &n) {
  return compose(
      [](const mpz_class &k) -> mpz_class {
        return mpz_class(k) + mpz_class(k);
      },
      n);
}

mpz_class
LambdaReturnsExpressionTemplateGmp::ntotal(const List<List<mpz_class>> &ls) {
  return ls.template fold_right<mpz_class>(
      [](const List<mpz_class> &l, const mpz_class &w) -> mpz_class {
        return mpz_class(l.length()) + w;
      },
      (0_mpz));
}

List<mpz_class>
LambdaReturnsExpressionTemplateGmp::succs(const List<mpz_class> &ns) {
  return ns.template map<mpz_class>(
      [](const mpz_class &x) -> mpz_class { return mpz_class(x) + 1; });
}

mpz_class
LambdaReturnsExpressionTemplateGmp::nattotal(const List<List<mpz_class>> &ls) {
  return ls.template fold_right<mpz_class>(
      [](const List<mpz_class> &l, const mpz_class &w) -> mpz_class {
        return mpz_class(l.length() + w) + 1;
      },
      (0_mpz));
}
