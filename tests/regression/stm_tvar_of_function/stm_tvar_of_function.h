#pragma once
/// @file
/// Crane bug: an STM `TVar` holding a function does not compile.
/// <tt>Monads\.STM</tt> maps `new_tvar` and `write_tvar` to `stm::newTVar(%a0)`
/// and
/// `stm::writeTVar(%a0, %a1)`, which deduce the variable's element type
/// from the value; a function value is a lambda, so `new_tvar (fun x => x)`
/// makes a `TVar<(lambda)>` where the program's type is
/// `TVar<crane::fn<uint64_t(uint64_t)>>` -- "no viable conversion" -- and
/// `write_tvar` of a lambda into a <tt>TVar\<crane::fn\<\.\.\.\>\></tt> finds
/// no
/// overload.

#include "fn.h"
#include "shared_block.h"
#include <cstdint>
#include <stm_adapter.h>
#include <variant>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

struct STMTvarOfFunction {
  static uint64_t fntv();
  static uint64_t created();
  static uint64_t fnw();
  static uint64_t written();
};
