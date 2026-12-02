#include "closure_map_escape.h"

ClosureMapEscape::mylist<crane::fn<uint64_t(uint64_t)>>
ClosureMapEscape::map_to_adders(const ClosureMapEscape::mylist<uint64_t> &l) {
  if (std::holds_alternative<ClosureMapEscape::mylist<uint64_t>::Mynil>(l.v())) {
    return mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
  } else {
    const auto &[h, t] =
        std::get<ClosureMapEscape::mylist<uint64_t>::Mycons>(l.v());
    const ClosureMapEscape::mylist<uint64_t> &t_value = *t;
    auto add_impl = [=](auto &_self_add, uint64_t x) -> uint64_t {
      if (x == 0) {
        return h;
      }
      uint64_t x_ = x - 1;
      return _self_add(_self_add, x_) + 1;
    };
    auto add = [=, add_impl = std::move(add_impl)](uint64_t x) -> uint64_t {
      return add_impl(add_impl, x);
    };
    return mylist<crane::fn<uint64_t(uint64_t)>>::mycons(std::move(add),
                                                         map_to_adders(t_value));
  }
}

uint64_t ClosureMapEscape::apply_first(
    const ClosureMapEscape::mylist<crane::fn<uint64_t(uint64_t)>> &fns,
    uint64_t arg) {
  if (std::holds_alternative<
          ClosureMapEscape::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
          fns.v())) {
    return 0;
  } else {
    const auto &[f, _] = std::get<
        ClosureMapEscape::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
        fns.v());
    return f(arg);
  }
}

uint64_t ClosureMapEscape::sum_apply(
    const ClosureMapEscape::mylist<crane::fn<uint64_t(uint64_t)>> &fns,
    uint64_t arg) {
  if (std::holds_alternative<
          ClosureMapEscape::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
          fns.v())) {
    return 0;
  } else {
    const auto &[f, rest] = std::get<
        ClosureMapEscape::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
        fns.v());
    return f(arg) + sum_apply(*rest, arg);
  }
}
