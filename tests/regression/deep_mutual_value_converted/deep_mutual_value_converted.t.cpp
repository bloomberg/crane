#include <deep_mutual_value_converted.h>

#include <cassert>

int main() {
  for (unsigned n : {0u, 3u, 200000u}) {
    assert(DeepMutualValueConverted::deep_run(n) == n + 4);
    assert(DeepMutualValueConverted::wide_run(n) == n);
  }
  return 0;
}
