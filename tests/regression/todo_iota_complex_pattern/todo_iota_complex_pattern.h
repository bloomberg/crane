#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct TodoIotaComplexPattern {
  template <typename A, typename B, typename C> struct Triple {
    // DATA
    A a0;
    B a1;
    C a2;

    // ACCESSORS
    Triple<A, B, C> clone() const { return {a0, a1, a2}; }

    // CREATORS
    static Triple<A, B, C> mktriple(A a0, B a1, C a2) {
      return {std::move(a0), std::move(a1), std::move(a2)};
    }
  };

  template <typename A, typename B, typename C, typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const A &, const B &, const C &>
  static P Triple_rect(F &&mkTriple, const Triple<A, B, C> &t) {
    const auto &[a, b, c] = t;
    return mkTriple(a, b, c);
  }

  template <typename A, typename B, typename C, typename P, typename F>
  static P Triple_rec(F &&mkTriple, const Triple<A, B, C> &t) {
    return Triple_rect<A, B, C, P>(mkTriple, t);
  }

  static uint64_t sum_triple(const Triple<uint64_t, uint64_t, uint64_t> &t);

  template <typename A, typename B, typename C>
  static Triple<B, C, A> rotate_triple(const Triple<A, B, C> &t) {
    const auto &[a, b, c] = t;
    return Triple<B, C, A>::mktriple(b, c, a);
  }

  static inline const uint64_t test1 =
      sum_triple(Triple<uint64_t, uint64_t, uint64_t>::mktriple(1, 2, 3));
  static inline const Triple<bool, uint64_t, uint64_t> test2 =
      rotate_triple<uint64_t, bool, uint64_t>(
          Triple<uint64_t, bool, uint64_t>::mktriple(10, true, 20));
};
