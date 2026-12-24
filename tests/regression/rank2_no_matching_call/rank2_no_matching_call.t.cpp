#include <rank2_no_matching_call.h>
#include <cassert>
#include <iostream>
int main() {
  // vm_compute gives t_1 = 196.
  assert(Rank2NoMatchingCall::t_1 == 196);
  std::cout << "All rank2_no_matching_call tests passed!" << std::endl;
  return 0;
}
