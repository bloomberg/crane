#pragma once
/// @file

#include <cstdint>
#include <utility>

struct NatModZero {
  /// In Rocq, <tt>Nat\.modulo n 0 = n</tt> — perfectly defined.
  /// But NatInt maps <tt>Nat\.modulo</tt> to `(%a0 % %a1)` with
  /// no zero guard — unlike <tt>Nat\.div</tt> which has one.
  /// So `my_mod n 0` produces `n % 0u` in C++ — UB (SIGFPE).
  static uint64_t my_mod(uint64_t x0_, uint64_t x1_);
  /// A "safe" divmod that a Rocq programmer would reasonably write,
  /// relying on the totality of <tt>Nat\.div</tt> and <tt>Nat\.modulo</tt>.
  /// In Rocq, `divmod n 0 = (0, n)`.
  /// In C++, the second component triggers UB.
  static std::pair<uint64_t, uint64_t> divmod(uint64_t a, uint64_t b);
};
