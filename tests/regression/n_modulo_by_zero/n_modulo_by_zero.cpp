#include "n_modulo_by_zero.h"

unsigned int NModuloByZero::a(unsigned int a0, unsigned int b) {
  return b == 0u ? a0 : a0 % b;
}
