#include <family_call_result_returned.h>

#include <cassert>

int main() {
  assert(FamilyCallResultReturned::t_f == 4u);
  assert(FamilyCallResultReturned::t_b == 1u);
  assert(FamilyCallResultReturned::t_squared == 16u);
  assert(FamilyCallResultReturned::t_listed == 4u);
  assert(FamilyCallResultReturned::t_carried == 5u);
  return 0;
}
