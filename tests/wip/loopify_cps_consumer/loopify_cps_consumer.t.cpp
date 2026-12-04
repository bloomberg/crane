#include <loopify_cps_consumer.h>

#include <cassert>

int main() {
  using M = LoopifyCpsConsumer;
  assert(M::m.has_value() && *M::m == 3);
  return 0;
}
