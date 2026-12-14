#include <uncurry_res_any_cast.h>
#include <cassert>
#include <iostream>
int main() {
  assert(UncurryResAnyCast::test == 9);
  assert(UncurryResAnyCast::test_erased == 10);
  std::cout << "All uncurry_res_any_cast tests passed!" << std::endl;
  return 0;
}
