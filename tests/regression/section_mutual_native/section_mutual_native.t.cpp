#include <section_mutual_native.h>

#include <cassert>

int main() {
  assert(SectionMutualNative::u(1000000) == 1000001u);
  assert(SectionMutualNative::t(1000000) == 1000001u);
  return 0;
}
