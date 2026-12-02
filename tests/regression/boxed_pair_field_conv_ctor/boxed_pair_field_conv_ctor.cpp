#include "boxed_pair_field_conv_ctor.h"

Exp0<crane::obj> pick(bool b) {
  return b ? Exp0<crane::obj>::ev(Nat::o()) : Exp0<crane::obj>::ev(Dt::dp());
}
