#include <curried_read_binder_type.h>
#include <cassert>
#include <iostream>
int main() {
  // vm_compute gives t_4 = 0.
  assert(CurriedReadBinderType::t_4 == 0);
  std::cout << "All curried_read_binder_type tests passed!" << std::endl;
  return 0;
}
