#include "mem_safety_probe12.h"

MemSafetyProbe12::wrap MemSafetyProbe12::pack_fn_let(uint64_t base) {
  crane::fn<uint64_t(uint64_t)> f = [=](uint64_t x) { return x + base; };
  return wrap::wrap0(std::move(f));
}

MemSafetyProbe12::wrap MemSafetyProbe12::pack_fn_direct(uint64_t base) {
  return wrap::wrap0(
      crane::fn<uint64_t(uint64_t)>([=](uint64_t x) { return x + base; }));
}

MemSafetyProbe12::wrap
MemSafetyProbe12::pack_composed(crane::fn<uint64_t(uint64_t)> f,
                                uint64_t base) {
  crane::fn<uint64_t(uint64_t)> g =
      [=, f = std::move(f)](uint64_t x) { return f(x) + base; };
  return wrap::wrap0(std::move(g));
}
