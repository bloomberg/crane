#include <typefix_curried_none_call.h>
#include <cassert>
#include <iostream>
int main() {
  std::cout << TypefixCurriedNoneCall::test << std::endl;
  assert(TypefixCurriedNoneCall::test == 2);
  std::cout << "All typefix_curried_none_call tests passed!" << std::endl;
  return 0;
}
