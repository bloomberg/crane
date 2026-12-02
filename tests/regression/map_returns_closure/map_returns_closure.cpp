#include "map_returns_closure.h"

List<crane::fn<uint64_t(uint64_t)>>
MapReturnsClosure::make_adders(const List<uint64_t> &xs) {
  return xs.template map<crane::fn<uint64_t(uint64_t)>>([](uint64_t _x0) {
    return [=](uint64_t _x1) -> uint64_t { return _x0 + _x1; };
  });
}

uint64_t
MapReturnsClosure::apply_all(const List<crane::fn<uint64_t(uint64_t)>> &fs,
                             uint64_t n) {
  return fs.template fold_left<uint64_t>(
      [=](uint64_t acc, const crane::fn<uint64_t(uint64_t)> &f) {
        return acc + f(n);
      },
      UINT64_C(0));
}
