#pragma once
/// @file

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

/// A type class becomes a C++ concept, so a constructor field whose Rocq type
/// is a class applied to a concrete type has no C++ type to be given. Crane
/// writes the concept's name where a type belongs, producing `Sz a0;` as a data
/// member and passing the instance `SzNat` as a value.
struct DictCtorField {
  template <typename A> struct Sz {
    crane::fn<uint64_t(A)> sz;
  };

  static inline const Sz<uint64_t> SzNat =
      Sz<uint64_t>{[](uint64_t n) { return n; }};

  struct box {
    // DATA
    Sz<uint64_t> a0;
    uint64_t a1;

    // ACCESSORS
    box clone() const { return {a0, a1}; }

    // CREATORS
    static box box0(Sz<uint64_t> a0, uint64_t a1) {
      return {std::move(a0), a1};
    }
  };

  template <typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const Sz<uint64_t> &,
                                   const uint64_t &>
  static P box_rect(F0 &&f, const box &b) {
    const auto &[s, n] = b;
    return f(s, n);
  }

  template <typename P, typename F0> static P box_rec(F0 &&f, const box &b) {
    return box_rect<P>(f, b);
  }

  static uint64_t run(const box &b);
  static inline const uint64_t test = run(box::box0(SzNat, UINT64_C(7)));
};
