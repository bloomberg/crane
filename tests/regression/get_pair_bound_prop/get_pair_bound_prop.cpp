#include "get_pair_bound_prop.h"

uint64_t GetPairBoundProp::get_reg(const GetPairBoundProp::state &s,
                                   uint64_t r) {
  return ListDef::nth<uint64_t>(r, s.ex_regs, 0);
}

List<uint64_t> GetPairBoundProp::set_reg(const GetPairBoundProp::state &s,
                                         uint64_t r, uint64_t v) {
  return update_nth<uint64_t>(r, v % 16, s.ex_regs);
}

uint64_t GetPairBoundProp::pair_base(uint64_t r) {
  return crane::saturating_sub(r, r % 2);
}

uint64_t GetPairBoundProp::get_pair(const GetPairBoundProp::state &s,
                                    uint64_t r) {
  uint64_t base = pair_base(r);
  return get_reg(s, base) % 16 * 16 + get_reg(s, base + 1) % 16;
}

List<uint64_t> GetPairBoundProp::set_pair(const GetPairBoundProp::state &s,
                                          uint64_t r, uint64_t v) {
  uint64_t base = pair_base(r);
  uint64_t hi = v / 16 % 16;
  uint64_t lo = v % 16;
  return update_nth<uint64_t>(base + 1, lo,
                              update_nth<uint64_t>(base, hi, s.ex_regs));
}

List<uint64_t> GetPairBoundProp::push_return(const GetPairBoundProp::state &s,
                                             uint64_t ret) {
  return List<uint64_t>::cons(ret % 4096, s.ex_stack).firstn(2);
}

GetPairBoundProp::state
GetPairBoundProp::execute(const GetPairBoundProp::state &s,
                          const GetPairBoundProp::instr &i) {
  if (std::holds_alternative<GetPairBoundProp::instr::NOP>(i.v())) {
    return state{s.ex_acc, s.ex_regs, s.ex_carry, (s.ex_pc + 1) % 4096,
                 s.ex_stack, s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::LDM>(i.v())) {
    const auto &[n] = std::get<GetPairBoundProp::instr::LDM>(i.v());
    return state{n % 16, s.ex_regs, s.ex_carry, (s.ex_pc + 1) % 4096,
                 s.ex_stack, s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::LD>(i.v())) {
    const auto &[r] = std::get<GetPairBoundProp::instr::LD>(i.v());
    return state{get_reg(s, r), s.ex_regs, s.ex_carry, (s.ex_pc + 1) % 4096,
                 s.ex_stack, s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::XCH>(i.v())) {
    const auto &[r] = std::get<GetPairBoundProp::instr::XCH>(i.v());
    uint64_t regv = get_reg(s, r);
    return state{regv, set_reg(s, r, s.ex_acc), s.ex_carry,
                 (s.ex_pc + 1) % 4096, s.ex_stack, s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::INC>(i.v())) {
    const auto &[r] = std::get<GetPairBoundProp::instr::INC>(i.v());
    return state{s.ex_acc, set_reg(s, r, get_reg(s, r) + 1), s.ex_carry,
                 (s.ex_pc + 1) % 4096, s.ex_stack, s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::ADD>(i.v())) {
    const auto &[r] = std::get<GetPairBoundProp::instr::ADD>(i.v());
    uint64_t sum =
        s.ex_acc + get_reg(s, r) + (s.ex_carry ? UINT64_C(1) : UINT64_C(0));
    return state{sum % 16, s.ex_regs, 16 <= sum, (s.ex_pc + 1) % 4096,
                 s.ex_stack, s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::SUB>(i.v())) {
    const auto &[r] = std::get<GetPairBoundProp::instr::SUB>(i.v());
    uint64_t diff = crane::saturating_sub(s.ex_acc + 16, get_reg(s, r));
    return state{diff % 16, s.ex_regs, get_reg(s, r) <= s.ex_acc,
                 (s.ex_pc + 1) % 4096, s.ex_stack, s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::IAC>(i.v())) {
    return state{(s.ex_acc + 1) % UINT64_C(16), s.ex_regs,
                 UINT64_C(16) <= s.ex_acc + 1, (s.ex_pc + 1) % 4096, s.ex_stack,
                 s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::DAC>(i.v())) {
    return state{(s.ex_acc + 15) % 16, s.ex_regs, !(s.ex_acc == 0),
                 (s.ex_pc + 1) % 4096, s.ex_stack, s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::CLC>(i.v())) {
    return state{s.ex_acc, s.ex_regs, false, (s.ex_pc + 1) % 4096, s.ex_stack,
                 s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::STC>(i.v())) {
    return state{s.ex_acc, s.ex_regs, true, (s.ex_pc + 1) % 4096, s.ex_stack,
                 s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::CMC>(i.v())) {
    return state{s.ex_acc, s.ex_regs, !s.ex_carry, (s.ex_pc + 1) % 4096,
                 s.ex_stack, s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::CMA>(i.v())) {
    return state{crane::saturating_sub(UINT64_C(15), s.ex_acc), s.ex_regs,
                 s.ex_carry, (s.ex_pc + 1) % 4096, s.ex_stack, s.ex_pair_bus,
                 s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::CLB>(i.v())) {
    return state{0, s.ex_regs, false, (s.ex_pc + 1) % 4096, s.ex_stack,
                 s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::RAL>(i.v())) {
    uint64_t acc_ = (2 * s.ex_acc + (s.ex_carry ? UINT64_C(1) : UINT64_C(0))) %
                    UINT64_C(16);
    bool carry_ =
        UINT64_C(16) <= 2 * s.ex_acc + (s.ex_carry ? UINT64_C(1) : UINT64_C(0));
    return state{acc_, s.ex_regs, carry_, (s.ex_pc + 1) % 4096, s.ex_stack,
                 s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::RAR>(i.v())) {
    uint64_t carry_bit;
    if (s.ex_carry) {
      carry_bit = 8;
    } else {
      carry_bit = 0;
    }
    return state{s.ex_acc / 2 + carry_bit, s.ex_regs, s.ex_acc % 2 == 1,
                 (s.ex_pc + 1) % 4096, s.ex_stack, s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::TCC>(i.v())) {
    return state{s.ex_carry ? UINT64_C(1) : UINT64_C(0), s.ex_regs, false,
                 (s.ex_pc + 1) % 4096, s.ex_stack, s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::TCS>(i.v())) {
    return state{s.ex_carry ? UINT64_C(10) : UINT64_C(9), s.ex_regs, false,
                 (s.ex_pc + 1) % 4096, s.ex_stack, s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::DAA>(i.v())) {
    uint64_t acc_;
    if (UINT64_C(10) <= s.ex_acc + 1) {
      acc_ = (s.ex_acc + 6) % 16;
    } else {
      acc_ = s.ex_acc;
    }
    return state{acc_, s.ex_regs, s.ex_carry, (s.ex_pc + 1) % 4096, s.ex_stack,
                 s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::KBP>(i.v())) {
    uint64_t a = s.ex_acc;
    uint64_t out;
    if (a == 0) {
      out = 0;
    } else if (a == 1) {
      out = 0;
    } else if (a == 2) {
      out = 1;
    } else if (a == 4) {
      out = 2;
    } else if (a == 8) {
      out = 3;
    } else {
      out = 15;
    }
    return state{out, s.ex_regs, s.ex_carry, (s.ex_pc + 1) % 4096, s.ex_stack,
                 s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::JUN>(i.v())) {
    const auto &[a] = std::get<GetPairBoundProp::instr::JUN>(i.v());
    return state{s.ex_acc, s.ex_regs, s.ex_carry, a % 4096, s.ex_stack,
                 s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::JMS>(i.v())) {
    const auto &[a] = std::get<GetPairBoundProp::instr::JMS>(i.v());
    return state{s.ex_acc, s.ex_regs, s.ex_carry, a % 4096,
                 push_return(s, s.ex_pc + 2), s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::JCN>(i.v())) {
    const auto &[c, a] = std::get<GetPairBoundProp::instr::JCN>(i.v());
    bool jump = c % 2 == 1 && s.ex_carry;
    return state{s.ex_acc, s.ex_regs, s.ex_carry,
                 jump ? a % 4096 : (s.ex_pc + 2) % 4096, s.ex_stack,
                 s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::FIM>(i.v())) {
    const auto &[r, d] = std::get<GetPairBoundProp::instr::FIM>(i.v());
    return state{s.ex_acc, set_pair(s, r, d), s.ex_carry, (s.ex_pc + 2) % 4096,
                 s.ex_stack, s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::SRC>(i.v())) {
    const auto &[r] = std::get<GetPairBoundProp::instr::SRC>(i.v());
    return state{s.ex_acc, s.ex_regs, s.ex_carry, (s.ex_pc + 1) % 4096,
                 s.ex_stack, get_pair(s, r), s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::FIN>(i.v())) {
    const auto &[r] = std::get<GetPairBoundProp::instr::FIN>(i.v());
    return state{s.ex_acc, set_pair(s, r, s.ex_pair_bus), s.ex_carry,
                 (s.ex_pc + 1) % 4096, s.ex_stack, s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::JIN>(i.v())) {
    const auto &[r] = std::get<GetPairBoundProp::instr::JIN>(i.v());
    return state{s.ex_acc, s.ex_regs, s.ex_carry, get_pair(s, r) % 4096,
                 s.ex_stack, s.ex_pair_bus, s.ex_ports};
  } else if (std::holds_alternative<GetPairBoundProp::instr::ISZ>(i.v())) {
    const auto &[r, a] = std::get<GetPairBoundProp::instr::ISZ>(i.v());
    uint64_t n = (get_reg(s, r) + 1) % UINT64_C(16);
    return state{s.ex_acc, set_reg(s, r, n), s.ex_carry,
                 n == 0 ? a % 4096 : (s.ex_pc + 2) % 4096, s.ex_stack,
                 s.ex_pair_bus, s.ex_ports};
  } else {
    const auto &[d] = std::get<GetPairBoundProp::instr::BBL>(i.v());
    return state{d % 16, s.ex_regs, s.ex_carry,
                 ListDef::nth<uint64_t>(0, s.ex_stack, 0), s.ex_stack.skipn(1),
                 s.ex_pair_bus, s.ex_ports};
  }
}
