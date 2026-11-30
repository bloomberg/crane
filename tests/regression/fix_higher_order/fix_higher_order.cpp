#include "fix_higher_order.h"

std::optional<crane::fn<uint64_t(uint64_t)>>
FixHigherOrder::make_wrapped(uint64_t base) {
  auto go_impl = [=](auto &_self_go, uint64_t x) -> uint64_t {
    if (x <= 0) {
      return base;
    }
    uint64_t x_ = x - 1;
    return (_self_go(_self_go, x_) + 1);
  };
  auto go = [=, go_impl = std::move(go_impl)](uint64_t x) -> uint64_t {
    return go_impl(go_impl, x);
  };
  return wrap_fn(std::move(go));
}

std::optional<std::optional<crane::fn<uint64_t(uint64_t)>>>
FixHigherOrder::make_double_wrapped(uint64_t base) {
  auto go_impl = [=](auto &_self_go, uint64_t x) -> uint64_t {
    if (x <= 0) {
      return base;
    }
    uint64_t x_ = x - 1;
    return (_self_go(_self_go, x_) + 1);
  };
  auto go = [=, go_impl = std::move(go_impl)](uint64_t x) -> uint64_t {
    return go_impl(go_impl, x);
  };
  return double_wrap(std::move(go));
}
