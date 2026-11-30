#include "div_by_literal_zero_guard.h"

uint64_t DivByLiteralZeroGuard::ev(const List<uint64_t> &l) {
  if (std::holds_alternative<typename List<uint64_t>::Nil>(l.v())) {
    return 12;
  } else {
    const auto &[_, a1] = std::get<typename List<uint64_t>::Cons>(l.v());
    return od(*a1);
  }
}

uint64_t DivByLiteralZeroGuard::od(const List<uint64_t> &l) {
  if (std::holds_alternative<typename List<uint64_t>::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[_, a1] = std::get<typename List<uint64_t>::Cons>(l.v());
    return ev(*a1);
  }
}
