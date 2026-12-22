#include <shared_method_field_kept_twice.h>

#include <cassert>

int main() {
  assert(SharedMethodFieldKeptTwice::t == 21u);
  return 0;
}
