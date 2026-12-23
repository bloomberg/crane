#pragma once
/// @file
/// Regression: `fold_left` over an empty list whose initial accumulator is a
/// non-recursive local fix applied to string lists. The fix is inlined into a
/// match on its first argument, which Core wraps in a coercion; a coerced
/// scrutinee was always read back from a box, so it was written
/// `List<std::string>(crane::any_cast<List<crane::obj>>( List<std::string>::cons("", ...)))`
/// and aborted with `std::bad_any_cast`. A coerced scrutinee lowered to a value
/// of the very type matched is now matched as it is, and `t = 1`. Found by
/// cranefuzz (round 46, FZ_SEP mode, seed 46009).

#include <cstdint>

struct InlinedFixStringListAnyCast {
  static constexpr uint64_t t = 1;
};
