#include <auto_expression_template_gmp.h>

#include <cassert>

int main() {
  using M = AutoExpressionTemplateGmp;
  assert(M::m == 8);
  return 0;
}
