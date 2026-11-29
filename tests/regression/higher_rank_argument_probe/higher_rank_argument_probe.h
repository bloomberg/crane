#pragma once

enum class Bool0;
enum class Bool0 { TRUE_, FALSE_ };

struct HigherRankArgumentProbe {
  template <typename F0> static Bool0 call_poly(F0 &&f) {
    return f(Bool0::TRUE_);
  }

  static inline const Bool0 sample =
      call_poly([]<typename A>(A x) -> A { return x; });
};
