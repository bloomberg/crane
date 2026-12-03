#pragma once
/// @file

#include <cstdint>
#include <utility>

struct OpcodeOperandDecode {
  enum class Instruction { NOP_, WRM_, WRR_, RDM_, DCL_ };

  template <typename P>
  static P instruction_rect(P nOP_, P wRM_, P wRR_, P rDM_, P dCL_,
                            Instruction i) {
    switch (i) {
    case Instruction::NOP_: {
      return nOP_;
    }
    case Instruction::WRM_: {
      return wRM_;
    }
    case Instruction::WRR_: {
      return wRR_;
    }
    case Instruction::RDM_: {
      return rDM_;
    }
    case Instruction::DCL_: {
      return dCL_;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P instruction_rec(P nOP_, P wRM_, P wRR_, P rDM_, P dCL_,
                           Instruction i) {
    return instruction_rect<P>(std::move(nOP_), std::move(wRM_),
                               std::move(wRR_), std::move(rDM_),
                               std::move(dCL_), i);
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
