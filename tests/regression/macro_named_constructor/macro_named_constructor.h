#pragma once
/// @file
/// Crane bug: a constructor named after a C or C++ standard macro breaks the
/// generated header. An enum-shaped inductive becomes an `enum class` whose
/// enumerators are the constructors' names in upper case, and `NAN`,
/// `INFINITY`, `EOF`, `NULL` or `ERRNO`-like names are macros once `<cmath>`,
/// `<cstdio>` or `<cerrno>` is included, so the preprocessor rewrites the
/// enumerator list into something that does not parse. The keyword avoidance
/// Crane applies to names does not cover macros. Rocq's own `float_class` has a
/// constructor `NaN`, emitted as `NAN`, so any use of `PrimFloat.classify` hits
/// this too.

#include <cmath>
#include <cstdint>
#include <utility>

enum class Float_class {
  PNORMAL,
  NNORMAL,
  PSUBN,
  NSUBN,
  PZERO,
  NZERO_,
  PINF,
  NINF,
  NAN_
};

struct MacroNamedConstructor {
  enum class Num { NAN_, INFINITY_, EOF_, NULL_, ERRNO };

  template <typename P>
  static P num_rect(P nAN, P iNFINITY, P eOF, P nULL, P errno_0, Num n) {
    switch (n) {
    case Num::NAN_: {
      return nAN;
    }
    case Num::INFINITY_: {
      return iNFINITY;
    }
    case Num::EOF_: {
      return eOF;
    }
    case Num::NULL_: {
      return nULL;
    }
    case Num::ERRNO: {
      return errno_0;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P num_rec(P nAN, P iNFINITY, P eOF, P nULL, P errno_0, Num n) {
    return num_rect<P>(std::move(nAN), std::move(iNFINITY), std::move(eOF),
                       std::move(nULL), std::move(errno_0), n);
  }

  static uint64_t code(Num n);
  static inline const uint64_t total = code(Num::EOF_) + code(Num::ERRNO);
  /// The standard library's own `float_class` has a `NAN` constructor.
  static bool is_normal(double f);
  static inline const bool two_is_normal = is_normal(0x1.4p+1);
};
