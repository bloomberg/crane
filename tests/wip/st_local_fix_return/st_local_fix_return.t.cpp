#include <st_local_fix_return.h>

#include <cassert>
#include <iostream>
#include <memory>

int main() {
  auto p = std::make_shared<uint64_t>(1);
  StLocalFixReturn::v2(p, 2);
  assert(*p == 10);
  std::cout << "All st_local_fix_return tests passed!" << std::endl;
  return 0;
}
