#include <typefix_curried_none_arg.h>
#include <cassert>
#include <iostream>
int main() {
  std::cout << TypefixCurriedNoneArg::test << std::endl;
  assert(TypefixCurriedNoneArg::test == 1);
  std::cout << "All typefix_curried_none_arg tests passed!" << std::endl;
  return 0;
}
