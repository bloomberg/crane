#pragma once
/// @file
/// Found by Ephyra round 28 (ST programs on main: `FZ_ST_MAIN`). A
/// tail-recursive local helper in the ST monad whose accumulator `acc` is
/// read only by a <tt>ST\.new_ref</tt> whose reference is never used. Seen with
/// pair-valued references (with a `nat` reference the read survived as an
/// unused `_x` and compiled). Kin of the st-code-rank2 round 26
/// `st_dead_stores` and round 5's `unused_let_local_fix_werror`.
///
/// Expected: compiles with the suite's flags; `result = 53`.
///
/// Fixed: the dead allocation was dropped, but the loop that replaces the
/// tail recursion still copied the parameter into `_loop_acc` and
/// reassigned it each iteration, which clang rejects under `-Werror` as set
/// but not used.  A finishing pass (`dead_stores`, ported from
/// st-code-rank2) drops a by-value variable only ever assigned.

#include <crane_itree.h>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>

enum class Refs;
/// The types a program sees: references and arrays holding values of a
/// type.
enum class Refs { BUILD_REFS };
/// The loop `h` allocates a reference from `acc` that nothing reads.
uint64_t st_1();

struct STDeadRefLoopParam {
  /// st_1 run in C++: `53`.
  static inline const uint64_t result = st_1();
};
