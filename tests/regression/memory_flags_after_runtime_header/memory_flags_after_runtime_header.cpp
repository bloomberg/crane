#include "memory_flags_after_runtime_header.h"

uint64_t MemoryFlagsAfterRuntimeHeader::sum(
    const MemoryFlagsAfterRuntimeHeader::tree &t0) {
  if (crane::holds_alternative<MemoryFlagsAfterRuntimeHeader::tree::L>(t0.v())) {
    return 0;
  }
  const auto &[l, n, r] =
      crane::get<MemoryFlagsAfterRuntimeHeader::tree::N>(t0.v());
  return sum(*l) + n + sum(*r);
}

uint64_t MemoryFlagsAfterRuntimeHeader::t() {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto k_1 = crane::immortal(tree::n(tree::l(), 2, tree::l()));
  uint64_t x = crane::rec<uint64_t, uint64_t>(
      [](uint64_t k) -> uint64_t {
        if (k == 0) {
          return 1;
        }
        uint64_t k0 = k - 1;
        return crane::rec_call<uint64_t, uint64_t>(k0);
      },
      UINT64_C(1));
  return x + sum(k_1);
}
