#include "functor_binder_scope_check.h"

uint64_t FunctorBinderScopeCheck::h(uint64_t a, Z z, const List<uint64_t> &l,
                                    uint64_t x) {
  return [&]() {
    auto go = [=](List<uint64_t> l0, crane::fn<uint64_t(uint64_t)> acc,
                  uint64_t x0) -> uint64_t {
      // Tail recursion as a loop.
      crane::fn<uint64_t(uint64_t)> cur_acc = std::move(acc);
      List<uint64_t> cur_l0 = std::move(l0);
      while (true) {
        if (std::holds_alternative<List<uint64_t>::Nil>(cur_l0.v_mut())) {
          return cur_acc(x0);
        } else {
          auto &[_, rest] = std::get<List<uint64_t>::Cons>(cur_l0.v_mut());
          const List<uint64_t> &rest_value = *rest;
          cur_acc = [&]() -> crane::fn<uint64_t(uint64_t)> {
            if (std::holds_alternative<Z::Z0>(z.v())) {
              return [=](uint64_t) { return a; };
            } else {
              List<uint64_t> l1 =
                  List<uint64_t>::cons(UINT64_C(0), List<uint64_t>::nil());
              if (std::holds_alternative<List<uint64_t>::Nil>(l1.v_mut())) {
                return std::move(cur_acc);
              } else {
                return [](uint64_t) { return UINT64_C(1); };
              }
            }
          }();
          cur_l0 = List<uint64_t>(rest_value);
        }
      }
    };
    return [=, l = l](uint64_t _pa0) {
      return go(l, [](uint64_t) { return UINT64_C(0); }, _pa0);
    };
  }()(x);
}
