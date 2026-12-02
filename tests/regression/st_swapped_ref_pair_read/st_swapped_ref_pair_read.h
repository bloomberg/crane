#pragma once
/// @file
/// A loop helper reading a pair through one of two references it swaps: the
/// read `*cur_p` is the mapped operation over a dereference, which starts with
/// a prefix pointer operator. Ephyra round 40: the `CRANE_CHECK_IR` check of
/// where a spliced value begins with `*` did not look through the mapped
/// operation and failed extraction. The pair is taken apart as
/// `auto [u, _] = *cur_q;`: the scrutinee is parenthesised only where a postfix
/// operator follows it. Expected: `t` is 19, as `vm_compute` gives.

#include <cstdint>
#include <memory>
#include <utility>

struct STSwappedRefPairRead {
  static uint64_t g();
  static inline const uint64_t t = g();
};
