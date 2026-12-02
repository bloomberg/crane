#pragma once
/// @file

/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool_ { TRUE_, FALSE_ };

struct HigherRankArgumentProbe {
  template <typename F0> static Bool_ call_poly(F0 &&f) {
    return f(Bool_::TRUE_);
  }

  static inline const Bool_ sample =
      call_poly([]<typename A>(A x) -> A { return x; });
};
