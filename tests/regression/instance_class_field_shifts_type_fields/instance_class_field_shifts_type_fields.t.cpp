#include <instance_class_field_shifts_type_fields.h>

#include <cassert>

int main() {
  using M = InstanceClassFieldShiftsTypeFields;
  assert(M::m == 14);
  assert(M::m2 == 1 + 10 + 3 + 100);
  assert(M::m3 == 1 + 3);
  return 0;
}
