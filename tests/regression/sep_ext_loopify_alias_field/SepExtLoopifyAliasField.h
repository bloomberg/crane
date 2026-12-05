#pragma once
/// @file
/// Regression, the alias variant of `sep_ext_loopify_unrequested_inductive`:
/// under `Crane Separate Extraction` with `Set Crane Loopify`, `compile`'s
/// frames store the fields of `Node`, typed `opa` and `box opa`, and write them
/// at what the alias unfolds to, `op` and `box op`. Nothing in the unit's terms
/// names `op` (only `opa`, and only in the constructors' declarations), so its
/// name was never planned and extraction stopped with
/// `Anomaly "Crane: a declaration names the inductive type head of (...SepExtAliasFieldOps.op, 0), which resolving it did not ask for."`.
/// Fixed by planning the names of a pattern's constructor argument types and of
/// what every type alias the unit names unfolds to
/// (Files.plan_referenced_names).

#include "small_vector.h"
#include <cstdint>
#include <utility>
#include <variant>

#include "Datatypes.h"
#include "SepExtAliasFieldInstr.h"
#include "SepExtAliasFieldOps.h"
#include "SepExtAliasFieldTree.h"

namespace SepExtLoopifyAliasField {
struct SepExtLoopifyAliasField {
  static Datatypes::List<SepExtAliasFieldInstr::Instr>
  compile(const SepExtAliasFieldTree::Tree &t);

  static const uint64_t &m() {
    static const uint64_t v = 1;
    return v;
  }
};
} // namespace SepExtLoopifyAliasField
