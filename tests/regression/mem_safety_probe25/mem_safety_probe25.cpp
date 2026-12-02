#include "mem_safety_probe25.h"

MemSafetyProbe25::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe25::build_adders(const MemSafetyProbe25::tree &t) {
  if (std::holds_alternative<MemSafetyProbe25::tree::Leaf>(t.v())) {
    return mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
  } else {
    const auto &[_, v, _] = std::get<MemSafetyProbe25::tree::Node>(t.v());
    return mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
        [=](uint64_t x) { return x + v; },
        mylist<crane::fn<uint64_t(uint64_t)>>::mynil());
  }
}

uint64_t MemSafetyProbe25::apply_first(
    const MemSafetyProbe25::mylist<crane::fn<uint64_t(uint64_t)>> &l,
    uint64_t x) {
  if (std::holds_alternative<
          MemSafetyProbe25::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(l.v())) {
    return x;
  } else {
    const auto &[f, _] = std::get<
        MemSafetyProbe25::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(l.v());
    return f(x);
  }
}
