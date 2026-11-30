#include "fix_capture_fn_arg.h"

std::pair<uint64_t, crane::fn<uint64_t(uint64_t)>>
FixCaptureFnArg::make_transform(crane::fn<uint64_t(uint64_t)> f,
                                uint64_t base) {
  auto go_impl = [=](auto &_self_go, uint64_t x) -> uint64_t {
    if (x <= 0) {
      return f(base);
    }
    uint64_t x_ = x - 1;
    return (_self_go(_self_go, x_) + 1);
  };
  auto go = [=, go_impl = std::move(go_impl)](uint64_t x) -> uint64_t {
    return go_impl(go_impl, x);
  };
  return std::make_pair(f(base), std::move(go));
}
