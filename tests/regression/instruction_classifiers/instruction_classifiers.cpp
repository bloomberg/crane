#include "instruction_classifiers.h"

uint64_t InstructionClassifiers::count_writes_acc(
    const List<InstructionClassifiers::instr_acc> &prog) {
  if (std::holds_alternative<List<InstructionClassifiers::instr_acc>::Nil>(
          prog.v())) {
    return 0;
  } else {
    const auto &[i, rest] =
        std::get<List<InstructionClassifiers::instr_acc>::Cons>(prog.v());
    return (i.writes_acc() ? UINT64_C(1) : UINT64_C(0)) +
           count_writes_acc(*rest);
  }
}

uint64_t InstructionClassifiers::count_writes_ram(
    const List<InstructionClassifiers::instr_ram> &prog) {
  if (std::holds_alternative<List<InstructionClassifiers::instr_ram>::Nil>(
          prog.v())) {
    return 0;
  } else {
    const auto &[i, rest] =
        std::get<List<InstructionClassifiers::instr_ram>::Cons>(prog.v());
    return (i.writes_ram() ? UINT64_C(1) : UINT64_C(0)) +
           count_writes_ram(*rest);
  }
}

uint64_t InstructionClassifiers::count_writes_regs(
    const List<InstructionClassifiers::instr_regs> &prog) {
  if (std::holds_alternative<List<InstructionClassifiers::instr_regs>::Nil>(
          prog.v())) {
    return 0;
  } else {
    const auto &[i, rest] =
        std::get<List<InstructionClassifiers::instr_regs>::Cons>(prog.v());
    return (i.writes_regs() ? UINT64_C(1) : UINT64_C(0)) +
           count_writes_regs(*rest);
  }
}

uint64_t InstructionClassifiers::count_jumps(
    const List<InstructionClassifiers::instr_jump> &prog) {
  if (std::holds_alternative<List<InstructionClassifiers::instr_jump>::Nil>(
          prog.v())) {
    return 0;
  } else {
    const auto &[i, rest] =
        std::get<List<InstructionClassifiers::instr_jump>::Cons>(prog.v());
    return (i.is_jump() ? UINT64_C(1) : UINT64_C(0)) + count_jumps(*rest);
  }
}
