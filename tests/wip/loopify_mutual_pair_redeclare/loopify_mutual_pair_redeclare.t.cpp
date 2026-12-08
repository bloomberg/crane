#include <loopify_mutual_pair_redeclare.h>

#include <cassert>

int main() {
  using M = LoopifyMutualPairRedeclare;
  auto t = M::tree::wrap(M::tag::tag0(M::tree::leaf(1u), M::tree::leaf(2u)));
  auto r = M::walk(t, 0u);
  assert(r.first == 10u && r.second == 8u);
  return 0;
}
