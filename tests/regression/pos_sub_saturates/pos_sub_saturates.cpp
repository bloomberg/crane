#include "pos_sub_saturates.h"

unsigned int PosSubSaturates::s(unsigned int x0_, unsigned int x1_) {
  return (x0_ > x1_ ? x0_ - x1_ : 1u);
}

unsigned int PosSubSaturates::p(unsigned int x0_) {
  return (x0_ > 1u ? x0_ - 1u : 1u);
}
