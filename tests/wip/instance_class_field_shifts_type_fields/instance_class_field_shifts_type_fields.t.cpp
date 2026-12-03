#include <instance_class_field_shifts_type_fields.h>

#include <cassert>

int main() {
  using M = InstanceClassFieldShiftsTypeFields;
  assert(M::m == 14);
  return 0;
}
