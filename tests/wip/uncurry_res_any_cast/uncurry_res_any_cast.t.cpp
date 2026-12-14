#include <uncurry_res_any_cast.h>
#include <cassert>
#include <iostream>
int main() {
  assert(UncurryResAnyCast::test == 9);
  std::cout << "All uncurry_res_any_cast tests passed!" << std::endl;
  return 0;
}
