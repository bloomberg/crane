#include <typefix_curried_fn_result.h>
#include <cassert>
#include <iostream>
int main() {
  assert(TypefixCurriedFnResult::test == 15);
  std::cout << "All typefix_curried_fn_result tests passed!" << std::endl;
  return 0;
}
