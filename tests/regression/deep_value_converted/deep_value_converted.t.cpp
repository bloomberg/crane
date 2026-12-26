#include <DeepValueConverted.h>

#include <cassert>

int main() {
  for (unsigned n : {0u, 1u, 5u, 200000u}) {
    assert(DeepValueConverted::list_run(n) == n);
    assert(DeepValueConverted::left_run(n) == n);
    assert(DeepValueConverted::right_run(n) == n);
  }
  return 0;
}
