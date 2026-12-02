#include "list_erasure_ctor_typename.h"

std::optional<crane::fn<uint64_t(uint64_t)>>
ListErasureCtorTypename::pick(uint64_t n) {
  return List::nth_error<crane::fn<uint64_t(uint64_t)>>(
      List::list<crane::fn<uint64_t(uint64_t)>>::cons(
          [](uint64_t k) { return k + 1; },
          List::list<crane::fn<uint64_t(uint64_t)>>::cons(
              [](uint64_t k) { return k * 2; },
              List::list<crane::fn<uint64_t(uint64_t)>>::nil())),
      n);
}
