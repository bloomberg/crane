#include "closure_in_ctor.h"

ClosureInCtor::box ClosureInCtor::make_box_fix(uint64_t n) {
  auto add_impl = [=](auto &_self_add, uint64_t x) -> uint64_t {
    if (x <= 0) {
      return n;
    }
    uint64_t x_ = x - 1;
    return (_self_add(_self_add, x_) + 1);
  };
  auto add = [=, add_impl = std::move(add_impl)](uint64_t x) -> uint64_t {
    return add_impl(add_impl, x);
  };
  return box::box0(std::move(add));
}
