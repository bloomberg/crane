#include <rank2_obj_member_nt5.h>
#include <cassert>
#include <iostream>
int main() {
  // vm_compute gives t_3 = 46.
  assert(Rank2ObjMemberNt5::t_3 == 46);
  std::cout << "All rank2_obj_member_nt5 tests passed!" << std::endl;
  return 0;
}
