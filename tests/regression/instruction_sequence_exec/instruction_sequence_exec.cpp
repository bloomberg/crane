#include "instruction_sequence_exec.h"

InstructionSequenceExec::state InstructionSequenceExec::execute(
    InstructionSequenceExec::state s,
    const InstructionSequenceExec::instruction &i) {
  if (std::holds_alternative<InstructionSequenceExec::instruction::NOP_>(i.v())) {
    return s;
  } else if (
      std::holds_alternative<InstructionSequenceExec::instruction::INC_PC>(
          i.v())) {
    return state{s.pc_ + 1, s.acc_};
  } else {
    const auto &[n] =
        std::get<InstructionSequenceExec::instruction::ADD_ACC>(i.v());
    return state{s.pc_, s.acc_ + n};
  }
}

InstructionSequenceExec::state InstructionSequenceExec::exec_program(
    const List<InstructionSequenceExec::instruction> &prog,
    InstructionSequenceExec::state s) {
  if (std::holds_alternative<List<InstructionSequenceExec::instruction>::Nil>(
          prog.v())) {
    return s;
  } else {
    const auto &[i, rest] =
        std::get<List<InstructionSequenceExec::instruction>::Cons>(prog.v());
    return exec_program(*rest, execute(std::move(s), i));
  }
}
