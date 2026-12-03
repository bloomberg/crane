#include "functor_field_forwards_to_param.h"

bool FunctorFieldForwardsToParam::BoolDec::eq_dec(bool x, bool y) {
  if (x) {
    return y;
  }
  return !y;
}

bool FunctorFieldForwardsToParam::go(bool x, bool y) { return B::eq_dec(x, y); }

bool FunctorFieldForwardsToParam::go2(bool x, bool y) {
  return B::eq_dec2(x, y);
}
