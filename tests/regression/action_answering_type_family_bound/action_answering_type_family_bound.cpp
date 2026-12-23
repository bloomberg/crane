#include "action_answering_type_family_bound.h"

ActionAnsweringTypeFamilyBound::ty ActionAnsweringTypeFamilyBound::ask(bool b) {
  if (b) {
    return UINT64_C(4);
  }
  return true;
}

uint64_t ActionAnsweringTypeFamilyBound::t() {
  uint64_t x = crane::any_cast<uint64_t>(ask(true));
  return x + 1;
}
