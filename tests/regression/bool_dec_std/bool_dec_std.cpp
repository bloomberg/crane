#include "bool_dec_std.h"

bool BoolDecStd::eqb_dec(bool a, bool b) { return Bool::bool_dec(a, b); }

bool Bool::bool_dec(bool b1, bool b2) {
  if (b1) {
    return b2;
  }
  return !b2;
}
