#include "deque_loop_head_captured_use_after_free.h"

uint64_t DequeLoopHeadCapturedUseAfterFree::compose(
    const crane::fn<uint64_t(uint64_t)> &f, const std::deque<uint64_t> &l) {
  std::deque<uint64_t> cur_l = l;
  crane::fn<uint64_t(uint64_t)> cur_f = f;
  while (true) {
    if (cur_l.empty()) {
      return cur_f(UINT64_C(1));
    } else {
      const uint64_t &t = cur_l.front();
      std::deque<uint64_t> r =
          std::deque<uint64_t>(cur_l.begin() + 1, cur_l.end());
      std::deque<uint64_t> _next_l = std::move(r);
      cur_f = [=](uint64_t x) { return cur_f(x) * 3 + t; };
      cur_l = std::move(_next_l);
    }
  }
}

std::deque<crane::fn<uint64_t(uint64_t)>>
DequeLoopHeadCapturedUseAfterFree::adders(
    std::deque<crane::fn<uint64_t(uint64_t)>> fs,
    const std::deque<uint64_t> &l) {
  std::deque<uint64_t> cur_l = l;
  std::deque<crane::fn<uint64_t(uint64_t)>> cur_fs = std::move(fs);
  while (true) {
    if (cur_l.empty()) {
      return cur_fs;
    } else {
      const uint64_t &t = cur_l.front();
      std::deque<uint64_t> r =
          std::deque<uint64_t>(cur_l.begin() + 1, cur_l.end());
      std::deque<uint64_t> _next_l = std::move(r);
      cur_fs = [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(
          crane::fn<uint64_t(uint64_t)>([=](uint64_t x) { return x * 3 + t; }),
          std::move(cur_fs));
      cur_l = std::move(_next_l);
    }
  }
}

uint64_t DequeLoopHeadCapturedUseAfterFree::affine(
    const crane::fn<uint64_t(uint64_t)> &f,
    const std::deque<std::pair<uint64_t, uint64_t>> &l) {
  std::deque<std::pair<uint64_t, uint64_t>> cur_l = l;
  crane::fn<uint64_t(uint64_t)> cur_f = f;
  while (true) {
    if (cur_l.empty()) {
      return cur_f(UINT64_C(1));
    } else {
      const std::pair<uint64_t, uint64_t> &p = cur_l.front();
      std::deque<std::pair<uint64_t, uint64_t>> r =
          std::deque<std::pair<uint64_t, uint64_t>>(cur_l.begin() + 1,
                                                    cur_l.end());
      const auto &[a, b] = p;
      std::deque<std::pair<uint64_t, uint64_t>> _next_l = std::move(r);
      cur_f = [=](uint64_t x) { return cur_f(x) * a + b; };
      cur_l = std::move(_next_l);
    }
  }
}

uint64_t
DequeLoopHeadCapturedUseAfterFree::small_digits(uint64_t s,
                                                const std::deque<uint64_t> &l) {
  std::deque<uint64_t> cur_l = l;
  while (true) {
    if (cur_l.empty()) {
      return s;
    } else {
      const uint64_t &t = cur_l.front();
      std::deque<uint64_t> r =
          std::deque<uint64_t>(cur_l.begin() + 1, cur_l.end());
      std::deque<uint64_t> _next_l = std::move(r);
      s = t <= 2 ? s * 10 + t : s * 10;
      cur_l = std::move(_next_l);
    }
  }
}

uint64_t
DequeLoopHeadCapturedUseAfterFree::squares(uint64_t s,
                                           const std::deque<uint64_t> &l) {
  std::deque<uint64_t> cur_l = l;
  while (true) {
    if (cur_l.empty()) {
      return s;
    } else {
      const uint64_t &t = cur_l.front();
      std::deque<uint64_t> r =
          std::deque<uint64_t>(cur_l.begin() + 1, cur_l.end());
      std::deque<uint64_t> _next_l = std::move(r);
      uint64_t u = s * 10;
      s = u * u + t;
      cur_l = std::move(_next_l);
    }
  }
}
