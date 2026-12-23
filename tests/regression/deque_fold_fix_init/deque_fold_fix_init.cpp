#include "deque_fold_fix_init.h"

uint64_t DequeFoldFixInit::compose_all(const std::deque<uint64_t> &l,
                                       const std::deque<uint64_t> &base,
                                       uint64_t a0) {
  return [](auto _f, const auto &_l, auto _a) {
    for (const auto &_x : _l) _a = _f(_a, _x);
    return _a;
  }(
      [](crane::fn<uint64_t(uint64_t)> acc,
         uint64_t k) -> crane::fn<uint64_t(uint64_t)> {
        return [=, acc = std::move(acc)](uint64_t x) { return acc(x) + k; };
      },
      l,
      crane::fn<uint64_t(uint64_t)>([&]() {
        auto go = [](std::deque<uint64_t> m, crane::fn<uint64_t(uint64_t)> acc,
                     uint64_t x) -> uint64_t {
          crane::fn<uint64_t(uint64_t)> cur_acc = std::move(acc);
          std::deque<uint64_t> cur_m = std::move(m);
          while (true) {
            if (cur_m.empty()) {
              return cur_acc(x);
            } else {
              const uint64_t &j = cur_m.front();
              std::deque<uint64_t> r =
                  std::deque<uint64_t>(cur_m.begin() + 1, cur_m.end());
              cur_acc = [=, cur_acc = std::move(cur_acc)](uint64_t x0) {
                return cur_acc(x0) + j;
              };
              cur_m = std::move(r);
            }
          }
        };
        return [=](uint64_t _pa0) {
          return go(base, [](uint64_t x) { return x; }, _pa0);
        };
      }()))(a0);
}

std::deque<uint64_t>
DequeFoldFixInit::with_let(bool b, const std::deque<uint64_t> &a0) {
  return [](auto _f, const auto &_l, auto _a) {
    for (const auto &_x : _l) _a = _f(_a, _x);
    return _a;
  }(
      [](crane::fn<std::deque<uint64_t>(std::deque<uint64_t>)> acc,
         uint64_t) -> crane::fn<std::deque<uint64_t>(std::deque<uint64_t>)> {
        return acc;
      },
      [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(UINT64_C(0), std::deque<uint64_t>{}),
      crane::fn<std::deque<uint64_t>(std::deque<uint64_t>)>([&]() {
        bool c = !b;
        return [=](std::deque<uint64_t> l) -> std::deque<uint64_t> {
          if (c) {
            return [](auto _a0, auto _a1) {
              _a1.push_front(_a0);
              return _a1;
            }(UINT64_C(1), std::move(l));
          }
          return l;
        };
      }()))(a0);
}
