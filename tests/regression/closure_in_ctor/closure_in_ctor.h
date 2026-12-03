#pragma once
/// @file

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct ClosureInCtor {
  struct box {
    // TYPES
    struct Box0 {
      crane::fn<uint64_t(uint64_t)> a0;
    };

    struct Empty {};

    using variant_t = std::variant<Box0, Empty>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    box() {}

    explicit box(Box0 _v) : v_(std::move(_v)) {}

    explicit box(Empty _v) : v_(_v) {}

    static box box0(crane::fn<uint64_t(uint64_t)> a0) {
      return box(Box0{std::move(a0)});
    }

    static box empty() { return box(Empty{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &,
                                   const crane::fn<uint64_t(uint64_t)> &>
  static P box_rect(F &&box0, P empty, const box &b) {
    if (std::holds_alternative<box::Empty>(b.v())) {
      return empty;
    }
    const auto &[n] = std::get<box::Box0>(b.v());
    return box0(n);
  }

  template <typename P, typename F>
  static P box_rec(F &&box0, P empty, const box &b) {
    return box_rect<P>(box0, std::move(empty), b);
  }

  /// A local fixpoint captures the function parameter @p n and is stored in
  /// `Box` — a user-defined inductive (not option, not pair).
  ///
  /// BUG: Local fixpoints generate `std::function` with `&` capture (needed for
  /// self-reference). This `&` also captures @p n by reference. The fixpoint
  /// escapes through `Box`, so `return_captures_by_value` does NOT apply. After
  /// `ClosureInCtor::make_box_fix` returns, @p n is destroyed, and the captured
  /// reference dangles.
  ///
  /// Difference from fix_escape_capture: escapes through a CUSTOM INDUCTIVE
  /// constructor, not a pair.
  static box make_box_fix(uint64_t n);
  /// test1: make_box_fix(5) returns Box(add) where add(x) = x + 5. Expected:
  /// add(3) = 5 + 3 = 8. Bug: `&` captures dangling reference to `n`.
  static inline const uint64_t test1 = []() {
    auto &&_sv = make_box_fix(5);
    if (std::holds_alternative<box::Empty>(_sv.v())) {
      return UINT64_C(999);
    } else {
      const auto &[f] = std::get<box::Box0>(_sv.v());
      return f(UINT64_C(3));
    }
  }();
  /// test2: Interleave noise between closure creation and use. Expected:
  /// add(10) = 42 + 10 = 52.
  static inline const uint64_t test2 = []() {
    box b = make_box_fix(42);
    if (std::holds_alternative<box::Empty>(b.v())) {
      return UINT64_C(999);
    } else {
      const auto &[f] = std::get<box::Box0>(b.v());
      return f(UINT64_C(10));
    }
  }();
  /// test3: Two boxes — capture different parameters. Expected: add_10(0) +
  /// add_20(0) = 10 + 20 = 30.
  static inline const uint64_t test3 = []() {
    box b1 = make_box_fix(10);
    box b2 = make_box_fix(20);
    if (std::holds_alternative<box::Empty>(b1.v())) {
      return UINT64_C(999);
    } else {
      const auto &[f1] = std::get<box::Box0>(b1.v());
      if (std::holds_alternative<box::Empty>(b2.v())) {
        return UINT64_C(999);
      } else {
        const auto &[f2] = std::get<box::Box0>(b2.v());
        return f1(UINT64_C(0)) + f2(UINT64_C(0));
      }
    }
  }();
};
