#include "family_with_type_binder_at_function.h"

uint64_t FamilyWithTypeBinderAtFunction::use2(uint64_t n) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto app2_1 =
      crane::immortal(app2<crane::fn<uint64_t(uint64_t)>>(
          [](uint64_t n0) {
            return [=](uint64_t x) { return x + n0; };
          },
          4));
  return app2_1(n);
}

uint64_t FamilyWithTypeBinderAtFunction::clos(const List<uint64_t> &l,
                                              uint64_t l0) {
  return grect<crane::fn<uint64_t(uint64_t)>, uint64_t>(
      []() {
        return [](uint64_t x) { return x; };
      }(),
      [](const auto &, const auto &, crane::fn<uint64_t(uint64_t)> k) {
        return [=, k = std::move(k)](uint64_t x) { return k(x + 1); };
      },
      l)(l0);
}
