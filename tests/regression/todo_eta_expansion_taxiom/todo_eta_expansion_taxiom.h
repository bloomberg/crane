#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct TodoEtaExpansionTaxiom {
  template <typename A, typename B> struct Pair {
    // DATA
    A a0;
    B a1;

    // ACCESSORS
    Pair<A, B> clone() const { return {a0, a1}; }

    // CREATORS
    static Pair<A, B> mkpair(A a0, B a1) {
      return {std::move(a0), std::move(a1)};
    }
  };

  template <typename A, typename B, typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const A &, const B &>
  static P Pair_rect(F0 &&f, const Pair<A, B> &p) {
    const auto &[a, b] = p;
    return f(a, b);
  }

  template <typename A, typename B, typename P, typename F0>
  static P Pair_rec(F0 &&f, const Pair<A, B> &p) {
    return Pair_rect<A, B, P>(f, p);
  }

  template <typename A, typename B>
  static Pair<B, A> swap_pair(const Pair<A, B> &p) {
    const auto &[a, b] = p;
    return Pair<B, A>::mkpair(b, a);
  }

  template <typename A, typename B> static A fst_pair(const Pair<A, B> &p) {
    const auto &[a, _] = p;
    return a;
  }

  static inline const Pair<bool, uint64_t> test_swap =
      swap_pair<uint64_t, bool>(Pair<uint64_t, bool>::mkpair(UINT64_C(3),
                                                             true));
  static inline const uint64_t test_fst = fst_pair<uint64_t, bool>(
      Pair<uint64_t, bool>::mkpair(UINT64_C(42), true));
};
