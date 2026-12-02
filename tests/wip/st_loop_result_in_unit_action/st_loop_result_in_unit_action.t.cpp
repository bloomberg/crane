// A loop helper returning a value inside an ST action returning nothing.
#include <st_loop_result_in_unit_action.h>

#include <cassert>
#include <iostream>

int main() {
  assert(STLoopResultInUnitAction::t == 2);
  std::cout << "st_loop_result_in_unit_action: ok" << std::endl;
  return 0;
}
