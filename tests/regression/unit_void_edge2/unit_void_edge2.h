#pragma once
/// @file
/// Edge cases for unit→void extraction — round 2. Focuses on variable usage
/// after unit binding.

#include <cstdint>
#include <iostream>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct UnitVoidEdge2 {
  static uint64_t take_unit();
  static void opaque_unit(uint64_t _x);
  static uint64_t let_use_as_arg(uint64_t n);
  static void let_return_unit(uint64_t n);
  static uint64_t let_match_unit(uint64_t n);
  static uint64_t let_chain_use(uint64_t n);
  static uint64_t let_use_in_if(uint64_t n, bool flag);
  static void mono_bind_return();
  static void mono_bind_rebind();
  static void mono_chain();
  static uint64_t mono_bind_match();
  static uint64_t mono_bind_opaque();
  static void count_down_unit(uint64_t n);
  static constexpr uint64_t call_fixpoint = 7;
  static inline const uint64_t fixpoint_result_used =
      []() { return take_unit(); }();

  template <typename F> static uint64_t call_and_discard(F &&, uint64_t n) {
    return n;
  }

  template <typename F>
    requires std::is_invocable_r_v<void, F &, uint64_t &>
  static uint64_t call_and_use(F &&f, uint64_t n) {
    f(n);
    return take_unit();
  }

  template <typename A, typename B, typename F>
    requires std::is_invocable_r_v<B, F &, const A &>
  static B apply(F &&f, const A &x) {
    return f(x);
  }

  static inline const uint64_t apply_take_unit =
      apply<std::monostate, uint64_t>(
          [](const std::monostate &) { return take_unit(); },
          std::monostate{});
  static std::optional<std::monostate> make_some_unit(bool b);
  static uint64_t use_option_unit(std::optional<std::monostate> o);
  static uint64_t compose_option_unit(bool b1, bool b2);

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

  template <typename A, typename B, typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const A &, const B &>
  static P pair_rect(F &&pair0, const pair<A, B> &p) {
    const auto &[a, b] = p;
    return pair0(a, b);
  }

  template <typename A, typename B, typename P, typename F>
  static P pair_rec(F &&pair0, const pair<A, B> &p) {
    return pair_rect<A, B, P>(pair0, p);
  }

  static pair<uint64_t, std::monostate> make_nat_unit_pair(uint64_t n);

  template <typename A, typename B> static A get_fst(const pair<A, B> &p) {
    const auto &[a, _] = p;
    return a;
  }

  static inline const uint64_t use_pair = []() {
    pair<uint64_t, std::monostate> p = make_nat_unit_pair(7);
    return get_fst<uint64_t, std::monostate>(p);
  }();
  static inline const uint64_t test_let_use = let_use_as_arg(5);
  static inline const uint64_t test_let_match = let_match_unit(3);
  static inline const uint64_t test_let_chain = let_chain_use(8);
  static inline const uint64_t test_let_if_t = let_use_in_if(4, true);
  static inline const uint64_t test_let_if_f = let_use_in_if(4, false);
  static inline const uint64_t test_call_fix = call_fixpoint;
  static inline const uint64_t test_fix_used = fixpoint_result_used;
  static inline const uint64_t test_call_discard =
      call_and_discard(
          [](const uint64_t &_wa0) {
            opaque_unit(_wa0);
            return std::monostate{};
          },
          11);
  static inline const uint64_t test_call_use =
      call_and_use(
          [](const uint64_t &_wa0) {
            opaque_unit(_wa0);
            return std::monostate{};
          },
          22);
  static inline const uint64_t test_apply_take = apply_take_unit;
  static inline const uint64_t test_option_use =
      use_option_unit(std::make_optional<std::monostate>(std::monostate{}));
  static inline const uint64_t test_compose = compose_option_unit(true, false);
  static inline const uint64_t test_use_pair = use_pair;
};
