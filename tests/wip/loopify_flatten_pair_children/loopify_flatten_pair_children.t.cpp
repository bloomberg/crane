#include <loopify_flatten_pair_children.h>

#include <cassert>

int main() {
  using M = LoopifyFlattenPairChildren;
  assert(M::m == 4);
  return 0;
}
