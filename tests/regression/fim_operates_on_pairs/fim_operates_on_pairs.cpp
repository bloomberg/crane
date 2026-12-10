#include "fim_operates_on_pairs.h"

uint64_t FimOperatesOnPairs::get_reg(const FimOperatesOnPairs::state &s,
                                     uint64_t r) {
  return ListDef::nth<uint64_t>(r, s.regs, 0);
}

FimOperatesOnPairs::state
FimOperatesOnPairs::set_reg(const FimOperatesOnPairs::state &s, uint64_t r,
                            uint64_t v) {
  return state{update_nth<uint64_t>(r, v % 16, s.regs)};
}

uint64_t FimOperatesOnPairs::get_reg_pair(const FimOperatesOnPairs::state &s,
                                          uint64_t r) {
  uint64_t base = crane::saturating_sub(r, r % 2);
  return get_reg(s, base) * 16 + get_reg(s, base + 1);
}

FimOperatesOnPairs::state
FimOperatesOnPairs::set_reg_pair(const FimOperatesOnPairs::state &s, uint64_t r,
                                 uint64_t v) {
  uint64_t base = crane::saturating_sub(r, r % 2);
  uint64_t hi = v / 16;
  uint64_t lo = v % 16;
  return set_reg(set_reg(s, base, hi), base + 1, lo);
}

FimOperatesOnPairs::state
FimOperatesOnPairs::execute_fim(const FimOperatesOnPairs::state &s, uint64_t r,
                                uint64_t v) {
  return set_reg_pair(s, r, v);
}
