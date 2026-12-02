#pragma once
/// @file
/// Test unit type extraction

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct UnitType {
  static constexpr std::monostate unit_val = std::monostate{};
  static void return_unit(uint64_t _x);
  static uint64_t take_unit();
  static uint64_t match_unit();

  template <typename A, typename B> struct pair {
    // DATA
    A a0;
    B a1;

    // ACCESSORS
    pair<A, B> clone() const { return {a0, a1}; }

    // CREATORS
    static pair<A, B> pair0(A a0, B a1) {
      return {std::move(a0), std::move(a1)};
    }
  };

  template <typename A, typename B, typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const A &, const B &>
  static P pair_rect(F0 &&f, const pair<A, B> &p) {
    const auto &[a, b] = p;
    return f(a, b);
  }

  template <typename A, typename B, typename P, typename F0>
  static P pair_rec(F0 &&f, const pair<A, B> &p) {
    return pair_rect<A, B, P>(f, p);
  }

  static inline const pair<uint64_t, std::monostate> pair_with_unit =
      pair<uint64_t, std::monostate>::pair0(UINT64_C(3), std::monostate{});
  static inline const pair<std::monostate, std::monostate> unit_pair =
      pair<std::monostate, std::monostate>::pair0(std::monostate{},
                                                  std::monostate{});
  static void unit_to_unit();

  template <typename A, typename B> static B seq(const A &, B b) { return b; }

  static inline const uint64_t sequenced = seq<std::monostate, uint64_t>(
      std::monostate{},
      seq<std::monostate, uint64_t>(std::monostate{}, UINT64_C(5)));
  static inline const uint64_t test_take = take_unit();
  static inline const uint64_t test_match = match_unit();
  static inline const uint64_t test_seq = sequenced;
};
