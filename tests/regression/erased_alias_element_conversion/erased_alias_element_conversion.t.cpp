#include <erased_alias_element_conversion.h>

#include <cassert>

int main() {
  for (unsigned n : {0u, 1u, 200000u}) {
    assert(ErasedAliasElementConversion::list_run(n) == n);
    assert(ErasedAliasElementConversion::left_run(n) == n);
    assert(ErasedAliasElementConversion::right_run(n) == n);
  }
  return 0;
}
