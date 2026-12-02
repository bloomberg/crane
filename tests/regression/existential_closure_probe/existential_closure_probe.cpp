#include "existential_closure_probe.h"

ExistentialClosureProbe::wrap ExistentialClosureProbe::pack_fn(uint64_t base) {
  return wrap::wrap0(
      crane::fn<uint64_t(uint64_t)>([=](uint64_t x) { return x + base; }));
}

uint64_t
ExistentialClosureProbe::apply_packed(const ExistentialClosureProbe::wrap &a,
                                      uint64_t w) {
  return unwrap<crane::fn<uint64_t(uint64_t)>>(a)(w);
}

ExistentialClosureProbe::wrap
ExistentialClosureProbe::pack_composed(uint64_t a, uint64_t b) {
  crane::fn<uint64_t(uint64_t)> f = [=](uint64_t x) { return x + a; };
  crane::fn<uint64_t(uint64_t)> g =
      [=, f = std::move(f)](uint64_t x) { return f(x) * b; };
  return wrap::wrap0(std::move(g));
}
