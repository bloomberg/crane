#include "set_cur_bank_modulo.h"

SetCurBankModulo::state
SetCurBankModulo::set_cur_bank(const SetCurBankModulo::state &s, uint64_t b) {
  auto NBANKS1 = NBANKS;
  return state{NBANKS1 != 0 ? b % NBANKS1 : b, s.acc};
}
