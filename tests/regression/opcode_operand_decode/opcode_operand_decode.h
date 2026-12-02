#pragma once
/// @file

#include <cstdint>
#include <utility>

struct OpcodeOperandDecode {
  enum class Instruction { NOP_, WRM_, WRR_, RDM_, DCL_ };

  template <typename P>
  static P instruction_rect(P f, P f0, P f1, P f2, P f3, Instruction i) {
    switch (i) {
    case Instruction::NOP_: {
      return f;
    }
    case Instruction::WRM_: {
      return f0;
    }
    case Instruction::WRR_: {
      return f1;
    }
    case Instruction::RDM_: {
      return f2;
    }
    case Instruction::DCL_: {
      return f3;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P instruction_rec(P f, P f0, P f1, P f2, P f3, Instruction i) {
    return instruction_rect<P>(std::move(f), std::move(f0), std::move(f1),
                               std::move(f2), std::move(f3), i);
  }

  static Instruction decode(uint64_t b1, uint64_t _x);
  static inline const uint64_t t = []() {
    switch (decode(224, 0)) {
    case Instruction::WRM_: {
      return UINT64_C(1);
    }
    default: {
      return UINT64_C(0);
    }
    }
  }();
};
