#pragma once
/// @file

#include "fn.h"
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct ValueTypeMatchFix {
  /// A non-recursive inductive (will be a value type).
  struct triple {
    // DATA
    uint64_t a0;
    uint64_t a1;
    uint64_t a2;

    // ACCESSORS
    triple clone() const { return {a0, a1, a2}; }

    // CREATORS
    static triple mktriple(uint64_t a0, uint64_t a1, uint64_t a2) {
      return {a0, a1, a2};
    }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const uint64_t &, const uint64_t &,
                                   const uint64_t &>
  static P triple_rect(F &&mkTriple, const triple &t) {
    const auto &[n, n0, n1] = t;
    return mkTriple(n, n0, n1);
  }

  template <typename P, typename F>
  static P triple_rec(F &&mkTriple, const triple &t) {
    return triple_rect<P>(mkTriple, t);
  }

  /// A fixpoint that captures a field from a value-type match.
  ///
  /// BUG HYPOTHESIS: `ValueTypeMatchFix::triple` is a value type
  /// (stack-allocated, non-recursive). When pattern matching on a value type,
  /// the fields are bound as references into the stack-allocated object. If a
  /// fixpoint captures these references by `&` and then escapes, the references
  /// dangle when the function returns and the value type is destroyed.
  ///
  /// This is different from pointer-based (shared_ptr) types where the field
  /// data lives on the heap and persists as long as the shared_ptr.
  static std::optional<crane::fn<uint64_t(uint64_t)>>
  make_adder_from_triple(const triple &t);
  /// test1: MkTriple 10 20 30 -\> base=60, go(5) = 60+5 = 65.
  static inline const uint64_t test1 = []() -> uint64_t {
    auto _cs = make_adder_from_triple(triple::mktriple(10, 20, 30));
    if (_cs.has_value()) {
      const crane::fn<uint64_t(uint64_t)> &f = *_cs;
      return f(UINT64_C(5));
    } else {
      return 999;
    }
  }();
  /// test2: With noise between creation and use.
  static inline const uint64_t test2 = []() {
    std::optional<crane::fn<uint64_t(uint64_t)>> o =
        make_adder_from_triple(triple::mktriple(100, 200, 300));
    uint64_t noise = 55;
    if (o.has_value()) {
      const crane::fn<uint64_t(uint64_t)> &f = *o;
      return f(UINT64_C(0)) + noise;
    } else {
      return UINT64_C(999);
    }
  }();
  /// Direct capture of pattern fields (no intermediate let binding).
  static std::optional<crane::fn<uint64_t(uint64_t)>>
  make_field_adder(const triple &t);
  /// test3: MkTriple 42 0 0 -\> a=42, go(3) = 42+3 = 45.
  static inline const uint64_t test3 = []() -> uint64_t {
    auto _cs = make_field_adder(triple::mktriple(42, 0, 0));
    if (_cs.has_value()) {
      const crane::fn<uint64_t(uint64_t)> &f = *_cs;
      return f(UINT64_C(3));
    } else {
      return 999;
    }
  }();
};
