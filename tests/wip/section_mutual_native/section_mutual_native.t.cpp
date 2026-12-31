#include <section_mutual_native.h>

#include <cassert>

int main() {
  assert(SectionMutualNative::u(100000) == 100000u);
  assert(SectionMutualNative::t(100000) == 100000u);
  return 0;
}
