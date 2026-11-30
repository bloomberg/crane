#include "canon_struct.h"

bool Bool::eqb(bool b1, bool b2) {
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
