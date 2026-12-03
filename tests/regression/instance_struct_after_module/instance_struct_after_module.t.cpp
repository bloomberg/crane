#include <instance_struct_after_module.h>

#include <cassert>

int main() {
  using M = InstanceStructAfterModule;
  assert(M::m == 1);
  return 0;
}
