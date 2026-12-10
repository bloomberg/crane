#include <constant_local_fix_string_view_argument.h>

#include <cassert>

int main() {
  assert(ConstantLocalFixStringViewArgument::k1.empty());
  assert(ConstantLocalFixStringViewArgument::k2(3u).empty());
  assert(ConstantLocalFixStringViewArgument::t == 0u);
  return 0;
}
