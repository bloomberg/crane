#include <SeparateMemoryFlagsAfterRuntimeHeader.h>

#include <cassert>

int main() {
  assert(SeparateMemoryFlagsAfterRuntimeHeader::SeparateMemoryFlagsAfterRuntimeHeader::t() == 2u);
  return 0;
}
