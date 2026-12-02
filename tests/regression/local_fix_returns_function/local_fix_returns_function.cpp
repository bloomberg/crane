#include "local_fix_returns_function.h"

uint64_t LocalFixReturnsFunction::t(const List<uint64_t> &l) {
  const crane::fn<uint64_t(uint64_t)> &acc = [](uint64_t x) { return x; };
  uint64_t x0 = 1;
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l0 = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l0->v())) {
      return x0 + 1;
    } else {
      const auto &[_, r] = std::get<List<uint64_t>::Cons>(cur_l0->v());
      cur_l0 = r.get();
    }
  }
}

std::optional<uint64_t> LocalFixReturnsFunction::g(uint64_t,
                                                   std::optional<uint64_t> x) {
  return []() {
    auto go = [](List<bool> l,
                 crane::fn<std::optional<uint64_t>(std::optional<uint64_t>)>,
                 std::optional<uint64_t>) -> std::optional<uint64_t> {
      // Tail recursion as a loop.
      List<bool> cur_l = std::move(l);
      while (true) {
        if (std::holds_alternative<List<bool>::Nil>(cur_l.v_mut())) {
          return std::optional<uint64_t>();
        } else {
          auto &[_, r] = std::get<List<bool>::Cons>(cur_l.v_mut());
          cur_l = List<bool>(*r);
        }
      }
    };
    return [=](std::optional<uint64_t> _pa0) {
      return go(
          List<bool>::nil(),
          [](std::optional<uint64_t>) { return std::optional<uint64_t>(); },
          _pa0);
    };
  }()(x);
}

std::optional<uint64_t> LocalFixReturnsFunction::h(uint64_t n,
                                                   std::optional<uint64_t> x) {
  return [&]() {
    auto go = [](List<bool> l, uint64_t acc,
                 std::optional<uint64_t> x0) -> std::optional<uint64_t> {
      // Tail recursion as a loop.
      List<bool> cur_l = std::move(l);
      while (true) {
        if (std::holds_alternative<List<bool>::Nil>(cur_l.v_mut())) {
          return x0.has_value() ? std::make_optional<uint64_t>(*x0 + acc)
                                : std::make_optional<uint64_t>(acc);
        } else {
          auto &[_, r] = std::get<List<bool>::Cons>(cur_l.v_mut());
          ++acc;
          cur_l = List<bool>(*r);
        }
      }
    };
    return [=](std::optional<uint64_t> _pa0) {
      return go(List<bool>::cons(true, List<bool>::nil()), n, _pa0);
    };
  }()(x);
}
