#pragma once
/// @file
/// A closure returned into a type family's box: `nary n` is
/// <tt>nat -\> \.\.\. -\> nat</tt> with `n` arguments, computed by a fixpoint,
/// so its C++ type is erased, and `sumn` returns a lambda at it. The lambda is
/// stored erased, `crane_erase_fn(...)`, as the curried reads of `t` open it,
/// and the return passes the `CRANE_CHECK_IR` typed fit check. Found by a hand
/// probe of cranefuzz round 53. `t = 7`.

#include "crane_fn.h"
#include <cstdint>
#include <functional>

struct NaryFunctionFamilyTypedFit {
  using nary = crane::obj;
  static nary sumn(uint64_t n, uint64_t acc);
  static inline const uint64_t t = crane::any_cast<uint64_t>(
      crane::any_cast<crane::fn<crane::obj(crane::obj)>>(
          crane::any_cast<crane::fn<crane::obj(crane::obj)>>(sumn(2, 0))(
              crane::obj(UINT64_C(3))))(crane::obj(UINT64_C(4))));
};
