#include <partial_argument_in_lambda.h>

#include <cassert>

int main() {
  using M = PartialArgumentInLambda;
  assert(M::m == 6);
  return 0;
}
