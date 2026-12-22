#include "unused_params_eta_move_check.h"

List<uint64_t> UnusedParamsEtaMoveCheck::h(uint64_t, const List<uint64_t> &) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pick_1 =
      crane::immortal(pick<crane::fn<List<uint64_t>(List<uint64_t>)>>(
          true,
          []() {
            auto _pa0 = List<List<uint64_t>>::nil();
            return [=](List<uint64_t> _x0) -> List<uint64_t> {
              return nth_or<List<uint64_t>>(_pa0, 0, std::move(_x0));
            };
          }(),
          [](List<uint64_t> l) { return l; }));
  return pick_1(List<uint64_t>::nil());
}
