#include "register_pair_ops.h"

uint64_t RegisterPairOps::get_reg(const RegisterPairOps::state &s, uint64_t r) {
  return ListDef::template nth<uint64_t>(r, s.regs, UINT64_C(0));
}

RegisterPairOps::state RegisterPairOps::set_reg(const RegisterPairOps::state &s,
                                                uint64_t r, uint64_t v) {
  return state{update_nth<uint64_t>(r, v % 16, s.regs)};
}

uint64_t RegisterPairOps::get_reg_pair(const RegisterPairOps::state &s,
                                       uint64_t r) {
  uint64_t base = std::sub_sat(r, r % 2);
  return get_reg(s, base) * 16 + get_reg(s, base + 1);
}

RegisterPairOps::state
RegisterPairOps::set_reg_pair(const RegisterPairOps::state &s, uint64_t r,
                              uint64_t v) {
  uint64_t base = std::sub_sat(r, r % 2);
  uint64_t hi = v / 16;
  uint64_t lo = v % 16;
  return set_reg(set_reg(s, base, hi), base + 1, lo);
}

uint64_t RegisterPairOps::pair_base(uint64_t r) {
  return std::sub_sat(r, r % 2);
}

uint64_t RegisterPairOps::pair_index(uint64_t r) { return r / 2; }

bool RegisterPairOps::pair_property(uint64_t r) {
  uint64_t p = pair_index(r);
  return ((p < 8) && ((r == 2 * p) || (r == 2 * p + 1)));
}

List<uint64_t> ListDef::seq(uint64_t start, uint64_t len) {
  if (len <= 0) {
    return List<uint64_t>::nil();
  }
  uint64_t len0 = len - 1;
  return List<uint64_t>::cons(start, ListDef::seq((start + 1), len0));
}
