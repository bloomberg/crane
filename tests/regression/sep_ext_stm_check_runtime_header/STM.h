#pragma once
/// @file
/// Software transactional memory, after Haskell's `Control.Concurrent.STM`:
/// transactional variables (TVars) and transactions over them, in the `itree`
/// of a program run by `run`.
///
/// A program is written against an abstract `TVars`, the type of TVars and
/// nothing more, and `run` takes it polymorphic in them:
/// `forall R : TVars, itree (runStmE R V +' E) A`, as `ST.run` takes a program
/// polymorphic in its `ST.Refs`. Inside the program a TVar is of an abstract
/// type, so the program cannot look into one, forge one, or return one from the
/// run; only the model, `model_tvars`, knows that a TVar is a location. Values
/// of different types share the TVars through `ST`'s codes: a TVar holding `A`
/// is a cell at the code a `ST.Code V A` instance gives `A`, so no operation
/// takes a code argument.
///
/// A transaction is an `itree (stmE R V)`: it makes, reads and writes TVars
/// (`tvarE`), and abandons itself (`retry`) or falls back to another
/// transaction (`or_else`) (`controlE`). `atomically` runs a transaction as one
/// step of the program (`runStmE`). `run` interprets a program, one transaction
/// after another, over `ST`'s store (`ST.mem`); the models under `Monads/STM/`
/// (write log, single global lock, atomic transactions, TL2) run transactions
/// of several threads interleaved, and all of them give `Retry` and `OrElse`
/// the meaning of `run_transaction`.
///
/// Extraction maps a TVar of every `TVars` to `stm::TVar<A>` of the C++ runtime
/// (`stm_adapter.h`, the same spellings in both flavours) and each operation to
/// its function there; the events, the class and the codes disappear.

#include "shared_block.h"
#include <stm_adapter.h>
#include <variant>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

namespace STM {
/// The type a program sees: TVars holding values of a type.
enum class TVars { BUILD_TVARS };
/// Proceed if @p b holds, else `retry`: a guard that waits for a condition.
void check(bool b);
} // namespace STM
