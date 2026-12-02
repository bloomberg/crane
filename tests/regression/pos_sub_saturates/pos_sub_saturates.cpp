#include "pos_sub_saturates.h"

unsigned int PosSubSaturates::s(unsigned int x, unsigned int y) {
  return x > y ? x - y : 1u;
}

unsigned int PosSubSaturates::p(unsigned int x) { return x > 1u ? x - 1u : 1u; }
