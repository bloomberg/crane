#include "cross_unit_duplicate_symbol_lib.h"

uint64_t Lib::len(const Lib::lst &l) {
  if (std::holds_alternative<Lib::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[_, r] = std::get<Lib::lst::Cons>(l.v());
    return len(*r) + 1;
  }
}
