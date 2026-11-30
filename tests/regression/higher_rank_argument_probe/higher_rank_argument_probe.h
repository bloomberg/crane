#pragma once
/// @file

enum class Bool0;
/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool0 { TRUE_, FALSE_ };

struct HigherRankArgumentProbe {
  template <typename F0> static Bool0 call_poly(F0 &&f) {
    return f(Bool0::TRUE_);
  }

  static inline const Bool0 sample =
      call_poly([]<typename A>(A x) -> A { return x; });
};
