#include "loopify_member_own_calls.h"

uint64_t LoopifyMemberOwnCalls::ja(uint64_t n) {
  if (n == 0) {
    return 0;
  }
  uint64_t m = n - 1;
  return List<uint64_t>::cons(m,
                              List<uint64_t>::cons(m,
                                                   List<uint64_t>::nil()))
      .template map<uint64_t>(
          [=](uint64_t _x0) -> uint64_t {
            return jb(m, _x0);
          })
      .template fold_left<uint64_t>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          UINT64_C(0));
}

uint64_t LoopifyMemberOwnCalls::jb(uint64_t n, uint64_t x) {
  if (n == 0) {
    return x;
  }
  uint64_t m = n - 1;
  return x + ja(m);
}

uint64_t LoopifyMemberOwnCalls::f1(uint64_t n) {
  if (n == 0) {
    return 0;
  }
  uint64_t n_ = n - 1;
  return 1 + f2(n_);
}

uint64_t LoopifyMemberOwnCalls::f2(uint64_t n) {
  if (n == 0) {
    return 0;
  }
  uint64_t n_ = n - 1;
  return 2 + f3(n_);
}

uint64_t LoopifyMemberOwnCalls::f3(uint64_t n) {
  if (n == 0) {
    return 0;
  }
  uint64_t n_ = n - 1;
  return 3 + f1(n_);
}
