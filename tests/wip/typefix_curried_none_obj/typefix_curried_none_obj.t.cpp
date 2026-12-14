#include <typefix_curried_none_obj.h>
#include <cassert>
#include <iostream>
int main() {
  assert(TypefixCurriedNoneObj::test == 10);
  std::cout << "All typefix_curried_none_obj tests passed!" << std::endl;
  return 0;
}
