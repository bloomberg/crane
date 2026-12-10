#include <nat_sub_saturating_name.h>

#include <cassert>

int main() {
  using M = NatSubSaturatingName;
  assert(M::monus(7u, 3u) == 4u);
  assert(M::monus(3u, 7u) == 0u);
  return 0;
}
