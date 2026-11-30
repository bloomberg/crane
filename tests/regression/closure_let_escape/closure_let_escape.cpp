#include "closure_let_escape.h"

std::optional<crane::fn<uint64_t(uint64_t)>>
ClosureLetEscape::make_fn_fix(uint64_t n) {
  uint64_t base = n * 2;
  auto add_impl = [=](auto &_self_add, uint64_t x) -> uint64_t {
    if (x <= 0) {
      return base;
    }
    uint64_t x_ = x - 1;
    return (_self_add(_self_add, x_) + 1);
  };
  auto add = [=, add_impl = std::move(add_impl)](uint64_t x) -> uint64_t {
    return add_impl(add_impl, x);
  };
  return std::make_optional<crane::fn<uint64_t(uint64_t)>>(std::move(add));
}

std::optional<crane::fn<uint64_t(uint64_t)>>
ClosureLetEscape::make_fn_multi(uint64_t n) {
  uint64_t a = n + 1;
  uint64_t b = a * 3;
  auto helper_impl = [=](auto &_self_helper, uint64_t x) -> uint64_t {
    if (x <= 0) {
      return a + b;
    }
    uint64_t x_ = x - 1;
    return (_self_helper(_self_helper, x_) + 1);
  };
  auto helper =
      [=, helper_impl = std::move(helper_impl)](uint64_t x) -> uint64_t {
        return helper_impl(helper_impl, x);
      };
  return std::make_optional<crane::fn<uint64_t(uint64_t)>>(std::move(helper));
}
