#pragma once
/// @file
/// Found by Ephyra (round 20). <tt>PrimArray\.default</tt> under
/// <tt>Mapping\.Std</tt>
/// (which maps <tt>PrimArray\.array</tt> to `persistent_array` through
/// <tt>Mapping\.Shared</tt>).
///
/// Expected: `dflt = 7`, the default element given to `make`.
///
/// Fixed: the C++ threw at static initialisation: "unrealized axiom:
/// Corelib.Array.PrimArray.default".  <tt>Mapping\.Shared</tt> mapped `make`,
/// `get`, `set`, `length`, `copy`, not `default`; it is now
/// `persistent_array::default_value()`.  The audit of the other primitive
/// types found PrimInt63 and PrimFloat primitives unmapped too, now mapped
/// and tested in `prim_int63_float_ops`; the BDE `persistent_array` did not
/// clamp `make`'s length to `max_length` and now does.  Also on main.

#include <cstdint>
#include <persistent_array.h>

struct PrimArrayDefault {
  static inline const persistent_array<uint64_t> arr =
      persistent_array<uint64_t>(INT64_C(2), UINT64_C(7));
  static inline const uint64_t dflt = arr.default_value();
};
