#pragma once
/// @file
/// Regression, found switching qedb's engine to `Crane Separate Extraction`:
/// with `Set Crane Loopify` on, separate extraction of a loopified function
/// that moves an `op` from one inductive (`tree`, in its own file) into another
/// (`instr`, in another file) stopped with
/// `Anomaly "Crane: a declaration names the inductive type head of (...SepExtLoopifyOps.op, 0), which resolving it did not ask for."`
/// (src/unit_plan/cpp_names.ml). The names a unit refers to are planned from
/// its Core terms and types (Files.plan_referenced_names); a pattern variable
/// carries no type there, so `op`, the type of `Node`'s field, was named
/// nowhere, but `compile`'s loop frame stores that field and writes its type.
/// In qedb the trigger was `Backend/Expr.v`'s `compile_scalar` (`SBinary`'s
/// operator goes into `IArith`). Fixed by planning the names of a pattern's
/// constructor argument types; `sep_ext_loopify_alias_field` covers a field
/// typed by an alias.

#include "small_vector.h"
#include <cstdint>
#include <utility>
#include <variant>

#include "Datatypes.h"
#include "SepExtLoopifyInstr.h"
#include "SepExtLoopifyOps.h"
#include "SepExtLoopifyTree.h"

namespace SepExtLoopifyUnrequestedInductive {
struct SepExtLoopifyUnrequestedInductive {
  static Datatypes::List<SepExtLoopifyInstr::Instr>
  compile(const SepExtLoopifyTree::Tree &t);

  static const uint64_t &m() {
    static const uint64_t v = 1;
    return v;
  }
};
} // namespace SepExtLoopifyUnrequestedInductive
