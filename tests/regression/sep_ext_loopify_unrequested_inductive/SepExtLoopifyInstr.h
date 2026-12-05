#pragma once
/// @file
/// An instruction carrying an operator; see
/// `SepExtLoopifyUnrequestedInductive`.

#include "SepExtLoopifyOps.h"

namespace SepExtLoopifyInstr {
struct Instr {
  // DATA
  SepExtLoopifyOps::Op a0;

  // ACCESSORS
  Instr clone() const { return {a0}; }

  // CREATORS
  static Instr ia(SepExtLoopifyOps::Op a0) { return {a0}; }
};
} // namespace SepExtLoopifyInstr
