#include "tt_at_computed_type.h"

List<crane::obj> TtAtComputedType::nats(uint64_t n) {
  if (n <= 0) {
    return List<crane::obj>::nil();
  }
  uint64_t m = n - 1;
  return List<crane::obj>::cons(crane::obj(), nats(m));
}

TtAtComputedType::tuple TtAtComputedType::ones(uint64_t n) {
  if (n <= 0) {
    return std::monostate{};
  }
  uint64_t m = n - 1;
  return std::make_pair(crane::obj(UINT64_C(1)), crane::obj(ones(m)));
}
