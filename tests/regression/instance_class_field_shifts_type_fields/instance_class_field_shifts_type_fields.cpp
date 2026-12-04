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

uint64_t InstanceClassFieldShiftsTypeFields::nat_tostr(uint64_t n) { return n; }

bool InstanceClassFieldShiftsTypeFields::nat_dec(uint64_t n, uint64_t x0) {
  if (n == 0) {
    return x0 == 0;
  }
  uint64_t n0 = n - 1;
  if (x0 == 0) {
    return false;
  }
  uint64_t n1 = x0 - 1;
  return nat_dec(n0, n1);
}
