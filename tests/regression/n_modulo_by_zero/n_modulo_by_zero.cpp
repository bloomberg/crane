#include "n_modulo_by_zero.h"

unsigned int NModuloByZero::a(unsigned int x0_, unsigned int x1_) {
  return (x1_ == 0u ? x0_ : x0_ % x1_);
}
