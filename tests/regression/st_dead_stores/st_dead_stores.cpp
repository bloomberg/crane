#include "st_dead_stores.h"

uint64_t written_only() {
  uint64_t k = 3;
  // Tail recursion as a loop.
  uint64_t cur_k = k;
  while (cur_k != 0) {
    --cur_k;
  }
  return 7;
}

uint64_t read_by_dead_store() {
  uint64_t k = 4;
  // Tail recursion as a loop.
  uint64_t cur_k = k;
  while (cur_k != 0) {
    --cur_k;
  }
  return cur_k;
}

uint64_t written_in_branch(bool b) {
  uint64_t x = [&]() -> uint64_t {
    if (b) {
      return 1;
    }
    return 2;
  }();
  return x + 10;
}

uint64_t written_in_unused_branch(bool b) {
  uint64_t s = 3;
  [&]() -> uint64_t {
    if (b) {
      ++s;
      return 1;
    }
    return 2;
  }();
  return s;
}

uint64_t STDeadStores::written_in_branch(bool b) {
  return ::written_in_branch(b);
}

uint64_t STDeadStores::written_in_unused_branch(bool b) {
  return ::written_in_unused_branch(b);
}
