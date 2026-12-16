#include <typefix_curried_global_fn_arg.h>
#include <cassert>
#include <iostream>
int main() {
  std::cout << TypefixCurriedGlobalFnArg::test << std::endl;
  assert(TypefixCurriedGlobalFnArg::test == 5);
  std::cout << "All typefix_curried_global_fn_arg tests passed!" << std::endl;
  return 0;
}
