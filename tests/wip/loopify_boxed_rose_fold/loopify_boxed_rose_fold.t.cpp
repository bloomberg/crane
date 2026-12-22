#include <loopify_boxed_rose_fold.h>

#include <cassert>

int main() {
  assert(LoopifyBoxedRoseFold::t_sum == 6u);
  assert(LoopifyBoxedRoseFold::t_mirror == 13u);
  assert(LoopifyBoxedRoseFold::t_size == 3u);
  return 0;
}
