#include "jcn_ops.h"

bool JcnOps::jcn_condition(const JcnOps::state &s, uint64_t cond) {
  uint64_t c1 = cond / 8;
  auto _once1 = cond / 4;
  uint64_t c2 = _once1 % UINT64_C(2);
  auto _once2 = cond / 2;
  uint64_t c3 = _once2 % UINT64_C(2);
  uint64_t c4 = cond % 2;
  bool base = (((s.acc == UINT64_C(0)) && (c2 == 1)) ||
               ((s.carry && (c3 == 1)) || (!(s.test_pin) && (c4 == 1))));
  if (c1 == 1) {
    return !(base);
  }
  return base;
}

uint64_t JcnOps::addr12_of_nat(uint64_t n) { return n % 4096; }

uint64_t JcnOps::pc_inc2(const JcnOps::state &s) {
  return addr12_of_nat(s.pc + UINT64_C(2));
}

uint64_t JcnOps::page_of(uint64_t p) { return p / 256; }

uint64_t JcnOps::page_base(uint64_t p) { return page_of(p) * 256; }

uint64_t JcnOps::base_for_next2(const JcnOps::state &s) {
  return page_base(pc_inc2(s));
}

uint64_t JcnOps::branch_target(const JcnOps::state &s, uint64_t cond,
                               uint64_t off) {
  if (jcn_condition(s, cond)) {
    return addr12_of_nat(base_for_next2(s) + off);
  }
  return addr12_of_nat(s.pc + UINT64_C(2));
}
