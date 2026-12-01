#pragma once
/// @file
/// A local loop helper threading a reference it takes by value -- one a
/// nested closure reads -- is not rewritten to capture the reference the
/// caller passes it: the helper moves from its parameter, and the
/// caller's reference, lent to it, is read after the call.  Ephyra round
/// 39.  Expected: `t` is 7, as `vm_compute` gives.

#include <crane_itree.h>
#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <utility>
#include <variant>

struct STRefParamMovedWhileLent {
  /// `h2` swaps the references it threads, and `h9`, nested in it, writes
  /// through one of them.
  static uint64_t g1(const std::shared_ptr<uint64_t> &p);
  static inline const uint64_t t = []() {
    std::shared_ptr<uint64_t> r0 = std::make_shared<uint64_t>(UINT64_C(2));
    return g1(std::move(r0));
  }();
};
