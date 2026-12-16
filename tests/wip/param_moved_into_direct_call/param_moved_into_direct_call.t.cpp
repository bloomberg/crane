#include <param_moved_into_direct_call.h>

#include <cassert>
#include <iostream>

int main() {
  std::cout << "t1 = " << ParamMovedIntoDirectCall::t1 << std::endl;
  assert(ParamMovedIntoDirectCall::t1 == 6);
  return 0;
}
