#include <local_fix_list_native.h>

#include <cassert>

int main() {
  assert(LocalFixListNative::top(100000) == 100000u);
  assert(LocalFixListNative::local(100000) == 100000u);
  assert(LocalFixListNative::flat(100000) == 100000u);
  return 0;
}
