#include "disassemble_ops.h"

DisassembleOps::instruction DisassembleOps::decode1(uint64_t b1, uint64_t b2) {
  return b1 % 2 == 0 ? instruction::nop2() : instruction::ldm2(b2 % 16);
}

List<uint64_t> DisassembleOps::drop_(uint64_t n, const List<uint64_t> &l) {
  if (n == 0) {
    return l;
  }
  uint64_t n_ = n - 1;
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return List<uint64_t>::nil();
  } else {
    const auto &[_, l_] = std::get<List<uint64_t>::Cons>(l.v());
    return drop_(n_, *l_);
  }
}

std::optional<std::pair<DisassembleOps::instruction, uint64_t>>
DisassembleOps::disassemble1(const List<uint64_t> &rom0, uint64_t addr) {
  auto &&_sv = drop_(addr, rom0);
  if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
    return std::optional<std::pair<DisassembleOps::instruction, uint64_t>>();
  } else {
    const auto &[b1, l] = std::get<List<uint64_t>::Cons>(_sv.v());
    auto &&_sv0 = *l;
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
      return std::optional<std::pair<DisassembleOps::instruction, uint64_t>>();
    } else {
      const auto &[b2, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
      return std::make_optional<
          std::pair<DisassembleOps::instruction, uint64_t>>(
          std::make_pair(decode1(b1, b2), addr + 2));
    }
  }
}

DisassembleOps::instruction DisassembleOps::decode2(uint64_t b1, uint64_t b2) {
  return b1 == 0 ? instruction::nop() : instruction::ldm(b2 % 16);
}

std::optional<std::pair<DisassembleOps::instruction, uint64_t>>
DisassembleOps::disassemble2(const List<uint64_t> &rom0, uint64_t addr) {
  auto &&_sv = drop<uint64_t>(addr, rom0);
  if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
    return std::optional<std::pair<DisassembleOps::instruction, uint64_t>>();
  } else {
    const auto &[b1, l] = std::get<List<uint64_t>::Cons>(_sv.v());
    auto &&_sv0 = *l;
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
      return std::optional<std::pair<DisassembleOps::instruction, uint64_t>>();
    } else {
      const auto &[b2, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
      return std::make_optional<
          std::pair<DisassembleOps::instruction, uint64_t>>(
          std::make_pair(decode2(b1, b2), addr + 2));
    }
  }
}

DisassembleOps::instruction DisassembleOps::decode3(uint64_t b1, uint64_t b2) {
  return decode2(b1, b2);
}

std::optional<std::pair<DisassembleOps::instruction, uint64_t>>
DisassembleOps::disassemble3(const List<uint64_t> &rom0, uint64_t addr) {
  auto &&_sv = drop<uint64_t>(addr, rom0);
  if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
    return std::optional<std::pair<DisassembleOps::instruction, uint64_t>>();
  } else {
    const auto &[b1, l] = std::get<List<uint64_t>::Cons>(_sv.v());
    auto &&_sv0 = *l;
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
      return std::optional<std::pair<DisassembleOps::instruction, uint64_t>>();
    } else {
      const auto &[b2, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
      return std::make_optional<
          std::pair<DisassembleOps::instruction, uint64_t>>(
          std::make_pair(decode3(b1, b2), addr + 2));
    }
  }
}

DisassembleOps::instruction DisassembleOps::decode4(uint64_t b1, uint64_t b2) {
  return decode2(b1, b2);
}

std::optional<std::pair<DisassembleOps::instruction, uint64_t>>
DisassembleOps::disassemble4(const List<uint64_t> &rom0, uint64_t addr) {
  auto &&_sv = drop<uint64_t>(addr, rom0);
  if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
    return std::optional<std::pair<DisassembleOps::instruction, uint64_t>>();
  } else {
    const auto &[b1, l] = std::get<List<uint64_t>::Cons>(_sv.v());
    auto &&_sv0 = *l;
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
      return std::optional<std::pair<DisassembleOps::instruction, uint64_t>>();
    } else {
      const auto &[b2, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
      return std::make_optional<
          std::pair<DisassembleOps::instruction, uint64_t>>(
          std::make_pair(decode4(b1, b2), addr + 2));
    }
  }
}
