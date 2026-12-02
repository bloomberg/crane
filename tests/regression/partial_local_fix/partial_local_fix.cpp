#include "partial_local_fix.h"

Nat PartialLocalFix::run(Bool_ x) {
  return []() {
    auto loop_impl = [](auto &_self_loop, Nat n, Bool_ b) -> Nat {
      if (std::holds_alternative<Nat::O>(n.v_mut())) {
        return Nat::o();
      } else {
        auto &[k] = std::get<Nat::S>(n.v_mut());
        switch (b) {
        case Bool_::TRUE_: {
          return Nat::s(_self_loop(_self_loop, *k, b));
        }
        case Bool_::FALSE_: {
          return _self_loop(_self_loop, *k, b);
        }
        default:
          std::unreachable();
        }
      }
    };
    auto loop = [=, loop_impl = std::move(loop_impl)](Nat n, Bool_ b) -> Nat {
      return loop_impl(loop_impl, std::move(n), b);
    };
    return [=](Bool_ _pa0) {
      return loop(
          Nat::s(
              Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))))),
          _pa0);
    };
  }()(x);
}
