#pragma once
/// @file

#include <cstdint>
#include <utility>

enum class Comparison { EQ, LT, GT };

/// A user inductive called `Comparison` and the standard library's `comparison`
/// (returned by `Nat.compare`) are emitted under the same C++ name, and the
/// later declaration wins. The match on `Nat.compare`'s result then looks for
/// `LT` in the user's type: "no member named 'LT' in
/// 'UserInductiveShadowsStdlib::Comparison'". The two types are unrelated in
/// Rocq; only their emitted names collide.
struct UserInductiveShadowsStdlib {
  enum class Comparison { LT_, EQ_, GT_ };

  template <typename P>
  static P Comparison_rect(P lt_0, P eq_0, P gt_0, Comparison c) {
    switch (c) {
    case Comparison::LT_: {
      return lt_0;
    }
    case Comparison::EQ_: {
      return eq_0;
    }
    case Comparison::GT_: {
      return gt_0;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P Comparison_rec(P lt_0, P eq_0, P gt_0, Comparison c) {
    return Comparison_rect<P>(std::move(lt_0), std::move(eq_0), std::move(gt_0),
                              c);
  }

  static uint64_t mine(Comparison c);
  static uint64_t theirs(uint64_t a, uint64_t b);
  /// The standard `comparison` named as a type inside the struct, where the
  /// bare name finds the user's `UserInductiveShadowsStdlib::Comparison`.
  static ::Comparison theirs_cmp(uint64_t a, uint64_t b);
  static inline const uint64_t run =
      mine(Comparison::EQ_) + theirs(1, 2) + []() {
        switch (theirs_cmp(3, 3)) {
        case ::Comparison::EQ: {
          return UINT64_C(10);
        }
        default: {
          return UINT64_C(0);
        }
        }
      }();
};
