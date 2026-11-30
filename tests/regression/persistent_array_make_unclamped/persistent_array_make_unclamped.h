#pragma once
/// @file
/// Crane bug: <tt>PrimArray\.make</tt> with a length above
/// <tt>PrimArray\.max_length</tt>
/// aborts the program.  Rocq's `make` clamps the length to `max_length`
/// (4194303), so `length (make n x)` is total; the `persistent_array(len, def)`
/// constructor allocates `len` elements as given, and the vector
/// throws `std::length_error` (or `std::bad_alloc` for a smaller oversized
/// length), which terminates the program.

#include <cstdint>
#include <persistent_array.h>

struct PersistentArrayMakeUnclamped {
  static inline const persistent_array<uint64_t> huge =
      persistent_array<uint64_t>(INT64_C(9223372036854775807), UINT64_C(0));
  static inline const int64_t len = huge.length();
};
