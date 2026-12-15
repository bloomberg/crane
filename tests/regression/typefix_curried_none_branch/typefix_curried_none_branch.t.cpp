#include <typefix_curried_none_branch.h>
#include <cassert>
#include <iostream>
int main() {
  std::cout << TypefixCurriedNoneBranch::test << std::endl;
  assert(TypefixCurriedNoneBranch::test == 1);
  std::cout << "All typefix_curried_none_branch tests passed!" << std::endl;
  return 0;
}
