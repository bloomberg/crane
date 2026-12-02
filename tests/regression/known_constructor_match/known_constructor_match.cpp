#include "known_constructor_match.h"

uint64_t KnownConstructorMatch::first_plus_length(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[a0, a1] = std::get<List<uint64_t>::Cons>(l.v());
    return a0 + a0 + a1->length();
  }
}
