#include "preserves_all_pairs.h"

uint64_t PreservesAllPairs::get_reg(const PreservesAllPairs::state &s,
                                    uint64_t r) {
  return ListDef::nth<uint64_t>(r, s.regs, 0);
}

uint64_t PreservesAllPairs::nibble_of_nat(uint64_t n) { return n % 16; }

uint64_t PreservesAllPairs::get_reg_pair(const PreservesAllPairs::state &s,
                                         uint64_t r) {
  uint64_t base = crane::saturating_sub(r, r % 2);
  return get_reg(s, base) * 16 + get_reg(s, base + 1);
}

PreservesAllPairs::state
PreservesAllPairs::execute_add(const PreservesAllPairs::state &s, uint64_t r) {
  return state{s.regs, nibble_of_nat(s.acc + get_reg(s, r))};
}

PreservesAllPairs::state
PreservesAllPairs::execute_ld(const PreservesAllPairs::state &s, uint64_t r) {
  return state{s.regs, get_reg(s, r)};
}

PreservesAllPairs::state
PreservesAllPairs::execute_sub(const PreservesAllPairs::state &s, uint64_t r) {
  return state{s.regs,
               nibble_of_nat(crane::saturating_sub(s.acc + 16, get_reg(s, r)))};
}
