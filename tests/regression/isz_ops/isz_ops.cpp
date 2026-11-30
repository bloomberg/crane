#include "isz_ops.h"

uint64_t IszOps::nibble_of_nat(uint64_t n) { return n % 16; }

uint64_t IszOps::get_reg(const IszOps::state &s, uint64_t r) {
  return ListDef::template nth<uint64_t>(r, s.regs, UINT64_C(0));
}

uint64_t IszOps::cycles_isz(const IszOps::state &s, uint64_t r) {
  uint64_t new_val = nibble_of_nat(get_reg(s, r) + 1);
  if (new_val == 0) {
    return 8;
  }
  return 16;
}

uint64_t IszOps::isz_iterations(uint64_t v) {
  if (v == 0) {
    return 16;
  }
  return std::sub_sat(UINT64_C(16), v);
}

bool IszOps::isz_loops(const IszOps::state &s, uint64_t r) {
  return !(nibble_of_nat(get_reg(s, r) + 1) == 0);
}

bool IszOps::isz_terminates(const IszOps::state &s, uint64_t r) {
  return nibble_of_nat(get_reg(s, r) + 1) == 0;
}
