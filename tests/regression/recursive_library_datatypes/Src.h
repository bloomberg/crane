#pragma once
/// @file
/// The library `Lib.v` extracts with `Crane Recursive Extraction Library`: a
/// file-level definition over `nat` and `list`, so that the extraction also
/// writes the standard library files it depends on.

#include <cstdint>
#include <type_traits>
#include <variant>

#include "Datatypes.h"

namespace Src {
struct T {
  // DATA
  uint64_t a0;

  // ACCESSORS
  T clone() const { return {a0}; }

  // CREATORS
  static T t0(uint64_t a0) { return {a0}; }

  template <typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
  P t_rect(F0 &&f) const {
    const auto &[n] = *this;
    return f(n);
  }

  template <typename P, typename F0> P t_rec(F0 &&f) const {
    return this->template t_rect<P>(f);
  }

  uint64_t get() const {
    const auto &[n] = *this;
    return n;
  }
};

const uint64_t r =
    T::t0(UINT64_C(4)).get() +
    Datatypes::List<uint64_t>::cons(
        UINT64_C(1), Datatypes::List<uint64_t>::cons(
                         UINT64_C(2),
                         Datatypes::List<uint64_t>::nil()))
        .length();
} // namespace Src
