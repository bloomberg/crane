#include <memory_flags_after_runtime_header.h>

#include <cassert>

int main() {
  static_assert(!crane::rc_is_atomic);
  assert(MemoryFlagsAfterRuntimeHeader::t() == 3u);
  return 0;
}
