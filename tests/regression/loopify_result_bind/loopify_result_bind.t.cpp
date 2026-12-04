#include <loopify_result_bind.h>

#include <cassert>

int main() {
  using M = LoopifyResultBind;
  assert(M::m.has_value() && *M::m == 6);
  return 0;
}
