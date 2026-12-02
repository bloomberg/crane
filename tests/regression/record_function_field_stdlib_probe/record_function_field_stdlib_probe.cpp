#include "record_function_field_stdlib_probe.h"

Bool_ Datatypes::negb(Bool_ b) {
  switch (b) {
  case Bool_::TRUE_: {
    return Bool_::FALSE_;
  }
  case Bool_::FALSE_: {
    return Bool_::TRUE_;
  }
  default:
    std::unreachable();
  }
}
