#include <local_fix_curried_function_list.h>
#include <iostream>
int main() {
  std::cout << LocalFixCurriedFunctionList::t << "\n";
  return LocalFixCurriedFunctionList::t == 1 ? 0 : 1;
}
