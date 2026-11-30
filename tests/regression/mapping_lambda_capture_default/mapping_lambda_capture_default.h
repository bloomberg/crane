#pragma once
/// @file

#include <cstdint>

/// Every definitions and early properties about binary integers
/// are placed in a module `Z` for qualification purpose.
struct Z {};

/// `ZInt` expands <tt>Z\.div</tt> and <tt>Z\.modulo</tt> into an
/// immediately-invoked lambda
/// that adjusts C++ truncation to Rocq's flooring.  That lambda is written
/// `&`, which C++ forbids for a lambda at class or namespace scope -- and a
/// top-level `Definition` is initialised exactly there.
/// <tt>Mapping\.DequeList</tt>'s
/// <tt>List\.rev</tt> has the same shape and the same failure. The dividend is
/// a
/// definition rather than a literal, which Core would fold.
struct MappingLambdaCaptureDefault {
  static constexpr int64_t a = -7;
  static inline const int64_t d = [](int64_t _a, int64_t _b) -> int64_t {
    if (_b == 0) return INT64_C(0);
    if (_b == -1) return static_cast<int64_t>(-static_cast<uint64_t>(_a));
    int64_t _q = _a / _b;
    int64_t _r = _a % _b;
    if (_r != 0 && ((_r < 0) != (_b < 0))) return _q - 1;
    return _q;
  }(a, INT64_C(2));
  static inline const int64_t m = [](int64_t _a, int64_t _b) -> int64_t {
    if (_b == 0) return _a;
    if (_b == -1) return INT64_C(0);
    int64_t _r = _a % _b;
    if (_r != 0 && ((_r < 0) != (_b < 0))) return _r + _b;
    return _r;
  }(a, INT64_C(2));
  static inline const int64_t run =
      static_cast<int64_t>(static_cast<uint64_t>(
          static_cast<int64_t>(static_cast<uint64_t>(d) * 10)) +
                           static_cast<uint64_t>(m));
};
