#pragma once
/// @file
/// The library `Lib.v` extracts with `Crane Recursive Extraction Library`: a
/// file-level definition over `nat` and `list`, so that the extraction also
/// writes the standard library files it depends on.

#include <cstdint>
#include <type_traits>
#include <variant>

namespace Src {
struct T {
  // DATA
  uint64_t a0;

  // ACCESSORS
  T clone() const { return {a0}; }

  // CREATORS
  static T t0(uint64_t a0) { return {a0}; }

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  P t_rect(F &&t0) const {
    const auto &[n] = *this;
    return t0(n);
  }

  template <typename P, typename F> P t_rec(F &&t0) const {
    return this->template t_rect<P>(t0);
  }

  uint64_t get() const {
    const auto &[n] = *this;
    return n;
  }
};

const uint64_t r = T::t0(4).get() + UINT64_C(2);
} // namespace Src
