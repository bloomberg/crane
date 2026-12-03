#include "instance_class_field_shifts_type_fields.h"

uint64_t InstanceClassFieldShiftsTypeFields::bool_tostr(bool b) {
  if (b) {
    return 1;
  }
  return 2;
}

bool InstanceClassFieldShiftsTypeFields::bool_dec(bool x, bool y) {
  if (x) {
    return y;
  }
  return !y;
}

uint64_t InstanceClassFieldShiftsTypeFields::f(
    const InstanceClassFieldShiftsTypeFields::e<
        InstanceClassFieldShiftsTypeFields::ops::unary,
        InstanceClassFieldShiftsTypeFields::ops::binary> &x) {
  if (std::holds_alternative<InstanceClassFieldShiftsTypeFields::e<
          InstanceClassFieldShiftsTypeFields::ops::unary,
          InstanceClassFieldShiftsTypeFields::ops::binary>::EU>(x.v())) {
    const auto &[u] = std::get<InstanceClassFieldShiftsTypeFields::e<
        InstanceClassFieldShiftsTypeFields::ops::unary,
        InstanceClassFieldShiftsTypeFields::ops::binary>::EU>(x.v());
    return ops::unary_tostr::toStr(u) +
           (EquivDec::equiv_dec<bool>(ops::unary_dec(), u, u) ? UINT64_C(10)
                                                              : UINT64_C(0));
  } else {
    const auto &[b] = std::get<InstanceClassFieldShiftsTypeFields::e<
        InstanceClassFieldShiftsTypeFields::ops::unary,
        InstanceClassFieldShiftsTypeFields::ops::binary>::EB>(x.v());
    return b;
  }
}
