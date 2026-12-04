#include <loopify_local_fix_in_frame.h>

#include <cassert>

int main() {
  using M = LoopifyLocalFixInFrame;
  assert(M::m);
  assert(M::m2);
  assert(!M::m3);
  return 0;
}
