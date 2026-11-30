#include "bool_dec_std.h"

bool BoolDecStd::eqb_dec(bool a, bool b) {
  if (Bool::bool_dec(a, b)) {
    return true;
  }
  return false;
}

bool Bool::bool_dec(bool b1, bool b2) {
  if (b1) {
    if (b2) {
      return true;
    }
    return false;
  }
  if (b2) {
    return false;
  }
  return true;
}
