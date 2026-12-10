#include "OptionalDerefMethodCall.h"

#include <cassert>

int main() {
  assert(OptionalDerefMethodCall::f.has_value());
  assert(*OptionalDerefMethodCall::f == 3u);
  return 0;
}
