#include <loopify_snd_then_moved.h>

#include <cassert>

int main() {
  using M = LoopifySndThenMoved;
  auto r = M::result;
  assert(r.first == 5u);
  assert(r.second == 0u);
  return 0;
}
