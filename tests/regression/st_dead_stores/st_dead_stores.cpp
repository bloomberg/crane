#include "st_dead_stores.h"

/// written_only, run in C++.
uint64_t written_only() {
  uint64_t _lc1_k = 3;
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  uint64_t _lc1_loop_k = _lc1_k;
  while (true) {
    if (_lc1_loop_k <= 0) {
      return 7;
    }
    uint64_t k_ = _lc1_loop_k - 1;
    _lc1_loop_k = k_;
  }
}

/// read_by_dead_store, run in C++.
uint64_t read_by_dead_store() {
  uint64_t _lc1_k = 4;
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  uint64_t _lc1_loop_k = _lc1_k;
  while (true) {
    if (_lc1_loop_k <= 0) {
      return _lc1_loop_k;
    }
    uint64_t k_ = _lc1_loop_k - 1;
    _lc1_loop_k = k_;
  }
}

/// written_in_branch, run in C++.
uint64_t written_in_branch(bool b) {
  uint64_t x = [&]() -> uint64_t {
    if (b) {
      return 1;
    }
    return 2;
  }();
  return x + 10;
}

/// written_in_unused_branch, run in C++.
uint64_t written_in_unused_branch(bool b) {
  uint64_t s = 3;
  [&]() -> uint64_t {
    if (b) {
      s = (s + 1);
      return 1;
    }
    return 2;
  }();
  return s;
}

/// written_in_branch, run in C++.
uint64_t STDeadStores::written_in_branch(bool b) {
  return ::written_in_branch(b);
}

/// written_in_unused_branch, run in C++.
uint64_t STDeadStores::written_in_unused_branch(bool b) {
  return ::written_in_unused_branch(b);
}
