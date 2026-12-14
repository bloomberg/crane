#include <functor_semty_field_match_obj.h>
#include <cassert>
#include <iostream>
int main() {
  std::cout << FunctorSemtyFieldMatchObj::test << std::endl;
  assert(FunctorSemtyFieldMatchObj::test == 3);
  assert(FunctorSemtyFieldMatchObj::test2 == 7);
  assert(FunctorSemtyFieldMatchObj::test3 == 9);
  assert(FunctorSemtyFieldMatchObj::test4 == 3);
  std::cout << "All functor_semty_field_match_obj tests passed!" << std::endl;
  return 0;
}
