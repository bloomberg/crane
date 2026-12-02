#include "reduced_call_let_argument_grouping.h"

uint64_t ReducedCallLetArgumentGrouping::g(uint64_t n) {
  return List<bool>::cons(true,
                          List<bool>::cons(true,
                                           List<bool>::nil()))
      .template map<uint64_t>(twice<crane::fn<uint64_t(bool)>>(
          [&]() {
            List<uint64_t> l =
                List<uint64_t>::cons(n * n, List<uint64_t>::nil());
            return l.template fold_left<
                crane::fn<crane::fn<uint64_t(bool)>(crane::fn<uint64_t(bool)>)>>(
                [](crane::fn<
                    crane::fn<uint64_t(bool)>(crane::fn<uint64_t(bool)>)> acc,
                   uint64_t) { return acc; },
                [](crane::fn<uint64_t(bool)>) {
                  return [](bool) { return UINT64_C(1); };
                });
          }(),
          [](bool) { return UINT64_C(0); }))
      .template fold_left<uint64_t>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          UINT64_C(0));
}
