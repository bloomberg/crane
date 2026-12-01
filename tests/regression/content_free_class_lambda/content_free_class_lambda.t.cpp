// Regression: lambdas and function values taking a content-free class
// (ST.Refs, STM.TVars) take no C++ parameter for it.
#include <content_free_class_lambda.h>

#include <cassert>
#include <iostream>

int main() {
  using M = ContentFreeClassLambda;
  assert(M::st_lambda == 8);
  assert(M::stm_lambda == 13);
  assert(M::st_partial(3) == 8);
  assert(M::stm_partial(3) == 13);
  assert(M::st_stored == 5);
  assert(M::st_passed == 6);
  assert(M::st_applied == 7);
  assert(M::st_twice == 18);
  std::cout << "content_free_class_lambda: ok" << std::endl;
  return 0;
}
