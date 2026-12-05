#pragma once
/// @file
/// An instruction carrying operators through the alias only; see
/// `SepExtLoopifyAliasField`.

#include <utility>

#include "SepExtAliasFieldOps.h"

namespace SepExtAliasFieldInstr {
struct Instr {
  // DATA
  SepExtAliasFieldOps::opa a0;
  SepExtAliasFieldOps::Box<SepExtAliasFieldOps::opa> a1;

  // ACCESSORS
  Instr clone() const { return {a0, a1}; }

  // CREATORS
  static Instr ia(SepExtAliasFieldOps::opa a0,
                  SepExtAliasFieldOps::Box<SepExtAliasFieldOps::opa> a1) {
    return {std::move(a0), std::move(a1)};
  }
};
} // namespace SepExtAliasFieldInstr
