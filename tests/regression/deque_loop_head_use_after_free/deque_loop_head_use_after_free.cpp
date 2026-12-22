#include "deque_loop_head_use_after_free.h"

std::string Str::join_onto(std::string s, const std::string &sep,
                           const std::deque<std::string> &l) {
  std::deque<std::string> cur_l = l;
  std::string cur_s = std::move(s);
  while (true) {
    if (cur_l.empty()) {
      return cur_s;
    } else {
      const std::string &t = cur_l.front();
      std::deque<std::string> l0 =
          std::deque<std::string>(cur_l.begin() + 1, cur_l.end());
      std::deque<std::string> _next_l = std::move(l0);
      cur_s =
          ((std::move(cur_s) + sep).substr(0, 16777211) + t).substr(0,
                                                                    16777211);
      cur_l = std::move(_next_l);
    }
  }
}

std::string Str::join(const std::string &sep,
                      const std::deque<std::string> &l) {
  if (l.empty()) {
    return "";
  } else {
    const std::string &s = l.front();
    std::deque<std::string> l0 =
        std::deque<std::string>(l.begin() + 1, l.end());
    return join_onto(s, sep, l0);
  }
}

uint64_t DequeLoopHeadUseAfterFree::digits(uint64_t s,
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
      s = s * 10 + t;
      cur_l = std::move(_next_l);
    }
  }
}

uint64_t DequeLoopHeadUseAfterFree::pairs(
    uint64_t s, const std::deque<std::pair<uint64_t, uint64_t>> &l) {
  std::deque<std::pair<uint64_t, uint64_t>> cur_l = l;
  while (true) {
    if (cur_l.empty()) {
      return s;
    } else {
      const std::pair<uint64_t, uint64_t> &p = cur_l.front();
      std::deque<std::pair<uint64_t, uint64_t>> r =
          std::deque<std::pair<uint64_t, uint64_t>>(cur_l.begin() + 1,
                                                    cur_l.end());
      const auto &[a, b] = p;
      std::deque<std::pair<uint64_t, uint64_t>> _next_l = std::move(r);
      s = s * 100 + a * 10 + b;
      cur_l = std::move(_next_l);
    }
  }
}
