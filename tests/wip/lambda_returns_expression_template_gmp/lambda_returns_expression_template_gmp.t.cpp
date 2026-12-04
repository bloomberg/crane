#include <lambda_returns_expression_template_gmp.h>

#include <cassert>

int main() {
  using M = LambdaReturnsExpressionTemplateGmp;
  assert(M::m == 4);
  return 0;
}
