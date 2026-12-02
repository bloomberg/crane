#include "sig_parameter_le_precondition.h"

uint64_t SigParameterLePrecondition::get(uint64_t _x, uint64_t e) {
  // Precondition: e <= _x
  assert(e <= _x);
  return e;
}

uint64_t SigParameterLePrecondition::get2(uint64_t _x, uint64_t e) {
  // Precondition: _x <= e
  assert(_x <= e);
  return e;
}
