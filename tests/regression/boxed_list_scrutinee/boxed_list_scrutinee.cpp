#include "boxed_list_scrutinee.h"

BoxedListScrutinee::sel BoxedListScrutinee::make(bool b, uint64_t n) {
  if (b) {
    return List<crane::obj>::cons(
        n, List<crane::obj>::cons(n + UINT64_C(1), List<crane::obj>::nil()));
  } else {
    return pt{n, n * UINT64_C(2)};
  }
}

uint64_t BoxedListScrutinee::head_of(uint64_t n) {
  auto &&_sv = List<uint64_t>(crane::any_cast<List<crane::obj>>(make(true, n)));
  if (std::holds_alternative<typename List<uint64_t>::Nil>(_sv.v())) {
    return UINT64_C(0);
  } else {
    const auto &[a0, _] = std::get<typename List<uint64_t>::Cons>(_sv.v());
    return a0;
  }
}

uint64_t BoxedListScrutinee::sum_of(uint64_t n) {
  return List<uint64_t>(crane::any_cast<List<crane::obj>>(make(true,
                                                               n)))
             .template fold_left<uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      UINT64_C(0));
}
