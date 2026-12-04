#include <partial_argument_in_lambda.h>

#include <cassert>

int main() {
  using M = PartialArgumentInLambda;
  assert(M::m == 6);
  assert(M::m1 == 7);
  assert(M::m2 == 8);
  assert(M::m3 == 7);
  assert(M::m4 == 6);
  assert(M::m5 == 3);
  return 0;
}
