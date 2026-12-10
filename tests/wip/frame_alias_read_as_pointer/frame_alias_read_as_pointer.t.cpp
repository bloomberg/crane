#include <frame_alias_read_as_pointer.h>

#include <cassert>

int main() {
  using M = FrameAliasReadAsPointer;
  assert(M::r1 == 8u);
  assert(M::r2 == 2u);
  return 0;
}
