#pragma once
/// @file
/// Crane bug: an array literal, elements `a`, `b`, `c` and default `d`, was
/// printed as the braced list `{a, b, c}`. `persistent_array` has no
/// constructor that takes one, so the generated C++ did not compile, and the
/// default `d` was dropped. A literal is what `Eval vm_compute` leaves of a
/// table computed in Rocq, so a table precomputed that way could not be
/// extracted. It is now its type's constructor,
/// `persistent_array<T>({a, b, c}, d)`.

#include <cstdint>
#include <persistent_array.h>

struct PersistentArrayLiteral {
  /// A literal held by a constant.
  static inline const persistent_array<uint64_t> digits =
      persistent_array<uint64_t>(
          {UINT64_C(3), UINT64_C(1), UINT64_C(4), UINT64_C(1), UINT64_C(5)},
          UINT64_C(9));
  /// Read inside the literal and past its end, where the default answers.
  static inline const uint64_t third = digits.get(INT64_C(2));
  static inline const uint64_t past_end = digits.get(INT64_C(7));
  static inline const int64_t size = digits.length();
  /// A literal used directly as the receiver of an operation.
  static uint64_t inline_get(int64_t i);
  /// A literal returned from a function, and one set afterwards.
  static persistent_array<uint64_t> pick(bool b);
  static inline const uint64_t picked_default = pick(false).default_value();
  static inline const uint64_t updated =
      (pick(true).set(INT64_C(1), UINT64_C(42))).get(INT64_C(1));
  /// A literal of literals.
  static inline const persistent_array<persistent_array<uint64_t>> grid =
      persistent_array<persistent_array<uint64_t>>(
          {persistent_array<uint64_t>({UINT64_C(1), UINT64_C(2)}, UINT64_C(0)),
           persistent_array<uint64_t>({UINT64_C(3), UINT64_C(4)}, UINT64_C(0))},
          persistent_array<uint64_t>({}, UINT64_C(0)));
  static inline const uint64_t corner = (grid.get(INT64_C(1))).get(INT64_C(1));
  /// The computed table a literal usually comes from.
  static inline const persistent_array<uint64_t> squares =
      persistent_array<uint64_t>({UINT64_C(0), UINT64_C(1), UINT64_C(4)},
                                 UINT64_C(0));
};
