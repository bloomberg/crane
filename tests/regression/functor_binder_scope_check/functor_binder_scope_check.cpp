#include "functor_binder_scope_check.h"

uint64_t FunctorBinderScopeCheck::h(uint64_t a, Z z, const List<uint64_t> &l,
                                    uint64_t x) {
  return [&]() {
    auto go = [=](List<uint64_t> l0, crane::fn<uint64_t(uint64_t)> acc,
                  uint64_t x0) -> uint64_t {
      crane::fn<uint64_t(uint64_t)> cur_acc = std::move(acc);
      List<uint64_t> cur_l0 = std::move(l0);
      while (auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l0.v_mut())) {
        const auto &[_, rest] = *c;
        cur_acc = [&]() -> crane::fn<uint64_t(uint64_t)> {
          if (std::holds_alternative<Z::Z0>(z.v())) {
            return [=](uint64_t) { return a; };
          } else {
            List<uint64_t> l1 = List<uint64_t>::cons(0, List<uint64_t>::nil());
            if (std::holds_alternative<List<uint64_t>::Nil>(l1.v())) {
              return std::move(cur_acc);
            }
            return [](uint64_t) { return UINT64_C(1); };
          }
        }();
        cur_l0 = List<uint64_t>(*rest);
      }
      return cur_acc(x0);
    };
    return [=, l = l](uint64_t _pa0) {
      return go(l, [](uint64_t) { return UINT64_C(0); }, _pa0);
    };
  }()(x);
}
