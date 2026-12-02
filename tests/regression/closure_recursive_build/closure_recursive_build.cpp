#include "closure_recursive_build.h"

ClosureRecursiveBuild::fn_list ClosureRecursiveBuild::build_adders(uint64_t n) {
  if (n == 0) {
    return fn_list::fnil();
  }
  uint64_t n_ = n - 1;
  auto adder_impl = [=](auto &_self_adder, uint64_t x) -> uint64_t {
    if (x == 0) {
      return n;
    }
    uint64_t x_ = x - 1;
    return _self_adder(_self_adder, x_) + 1;
  };
  auto adder = [=, adder_impl = std::move(adder_impl)](uint64_t x) -> uint64_t {
    return adder_impl(adder_impl, x);
  };
  return fn_list::fcons(std::move(adder), build_adders(n_));
}

uint64_t
ClosureRecursiveBuild::apply_first(const ClosureRecursiveBuild::fn_list &fl,
                                   uint64_t x) {
  if (std::holds_alternative<ClosureRecursiveBuild::fn_list::FNil>(fl.v())) {
    return 0;
  } else {
    const auto &[f, _] =
        std::get<ClosureRecursiveBuild::fn_list::FCons>(fl.v());
    return f(x);
  }
}

uint64_t
ClosureRecursiveBuild::apply_all_sum(const ClosureRecursiveBuild::fn_list &fl,
                                     uint64_t x) {
  if (std::holds_alternative<ClosureRecursiveBuild::fn_list::FNil>(fl.v())) {
    return 0;
  } else {
    const auto &[f, rest] =
        std::get<ClosureRecursiveBuild::fn_list::FCons>(fl.v());
    return f(x) + apply_all_sum(*rest, x);
  }
}
