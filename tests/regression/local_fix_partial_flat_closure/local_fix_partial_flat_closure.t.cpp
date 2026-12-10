#include <local_fix_partial_flat_closure.h>

#include <cassert>

int main() {
  using M = LocalFixPartialFlatClosure;
  assert(M::t(List<uint64_t>::cons(1u, List<uint64_t>::nil())));
  assert(!M::t(List<uint64_t>::nil()));
  return 0;
}
