#include "OptionalDerefMethodCall.h"

#include "OptionalDerefTy.h"

namespace OptionalDerefMethodCall {
std::optional<OptionalDerefTy::D> pick(uint64_t n) {
  if (n == 0) {
    return std::optional<OptionalDerefTy::D>();
  }
  return std::make_optional<OptionalDerefTy::D>(OptionalDerefTy::D::d0(n));
}

std::optional<uint64_t> pick2(uint64_t n) {
  return std::make_optional<uint64_t>(n);
}

std::optional<uint64_t> g(uint64_t n) {
  auto _cs = pick(n);
  return _cs.has_value() ? std::make_optional<uint64_t>((*_cs).low())
                         : pick2(n);
}

const std::optional<uint64_t> f = g(3);
} // namespace OptionalDerefMethodCall
