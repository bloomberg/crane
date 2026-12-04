#include <lambda_returns_expression_template_gmp.h>

#include <cassert>

int main() {
  using M = LambdaReturnsExpressionTemplateGmp;
  assert(M::m == 4);
  assert(M::bumped_sum == 9);
  assert(M::plus1_sum == 9);
  assert(M::viaf(5) == 11);
  assert(M::nm == 4);
  assert(M::succs_sum == 9);
  assert(M::natm == 7);
  return 0;
}
