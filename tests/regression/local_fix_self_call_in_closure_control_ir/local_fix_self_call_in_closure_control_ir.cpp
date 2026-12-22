#include "local_fix_self_call_in_closure_control_ir.h"

uint64_t LocalFixSelfCallInClosureControlIr::f(const List<uint64_t> &l) {
  auto go_impl = [](auto &_self_go, List<uint64_t> l0,
                    crane::fn<uint64_t(uint64_t)> a) -> uint64_t {
    if (std::holds_alternative<List<uint64_t>::Nil>(l0.v())) {
      return a(UINT64_C(1));
    }
    const auto &[_, r] = std::get<List<uint64_t>::Cons>(l0.v());
    const List<uint64_t> &r_value = *r;
    return _self_go(
        _self_go, r_value,
        [=, r_value = r_value, a = std::move(a)](uint64_t n) {
          return _self_go(_self_go, r_value, a) + n;
        });
  };
  List<uint64_t> l1 = l;
  crane::fn<uint64_t(uint64_t)> a1 = [](uint64_t x) { return x + 1; };
  return go_impl(go_impl, std::move(l1), std::move(a1));
}
