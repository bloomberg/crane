#include <loopify_mutual_bind.h>

#include <cassert>

int main() {
  using M = LoopifyMutualBind;
  assert(M::m.has_value() && *M::m == 3);
  return 0;
}
