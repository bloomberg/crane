#include "src_uses_pair_value.h"

uint64_t SrcUsesPairValue::get_reg(const SrcUsesPairValue::state &s,
                                   uint64_t r) {
  return ListDef::template nth<uint64_t>(r, s.regs, UINT64_C(0));
}

uint64_t SrcUsesPairValue::get_reg_pair(const SrcUsesPairValue::state &s,
                                        uint64_t r) {
  uint64_t base = std::sub_sat(r, r % 2);
  return get_reg(s, base) * 16 + get_reg(s, base + 1);
}

SrcUsesPairValue::state
SrcUsesPairValue::execute_src(const SrcUsesPairValue::state &s, uint64_t r) {
  uint64_t pair_val = get_reg_pair(s, r);
  uint64_t hi = pair_val / 16;
  return state{s.regs, hi, hi / 4, hi % 4, pair_val % 16};
}
