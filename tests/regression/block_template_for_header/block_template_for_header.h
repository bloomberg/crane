#pragma once
/// @file
/// A block template (`%result`) whose text holds a `for` header with an
/// empty clause, used as a value.  The printer writes a block's statements
/// one per line by splitting it at the semicolons that end them, and used to
/// split inside the header too, dropping the empty condition of
/// `for (init;; step)`.  As a value the block is an immediately invoked
/// lambda, which has to capture the locals its arguments read -- and only
/// then: a lambda at namespace scope may not have a capture default.

#include <cstdint>

struct BlockTemplateForHeader {
  static uint64_t next_after(uint64_t n);
  static inline const uint64_t past_ten = []() -> uint64_t {
    uint64_t _r;
    for (unsigned int _i = 0;; ++_i) {
      if (_i >= UINT64_C(10)) {
        _r = _i;
        break;
      }
    };
    return _r;
  }();
};
