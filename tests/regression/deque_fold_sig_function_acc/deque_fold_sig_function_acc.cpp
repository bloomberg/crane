#include "deque_fold_sig_function_acc.h"

crane::fn<uint64_t(uint64_t)>
DequeFoldSigFunctionAcc::f(const std::deque<uint64_t> &l) {
  return [](auto _f, auto _a, const auto &_l) {
    for (auto _it = _l.rbegin(); _it != _l.rend(); ++_it) _a = _f(*_it, _a);
    return _a;
  }(
      [](uint64_t y, crane::fn<uint64_t(uint64_t)>) {
        return [=](uint64_t n) { return n + y; };
      },
      crane::fn<uint64_t(uint64_t)>([](uint64_t) { return UINT64_C(0); }),
      l);
}
