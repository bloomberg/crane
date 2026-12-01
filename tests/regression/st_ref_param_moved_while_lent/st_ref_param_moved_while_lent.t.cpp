// Regression: a loop helper moving from a reference parameter keeps it a
// parameter; the caller's lent reference is read after the call.
#include <st_ref_param_moved_while_lent.h>

#include <cassert>
#include <iostream>

int main() {
  assert(STRefParamMovedWhileLent::t == 7);
  std::cout << "st_ref_param_moved_while_lent: ok" << std::endl;
  return 0;
}
