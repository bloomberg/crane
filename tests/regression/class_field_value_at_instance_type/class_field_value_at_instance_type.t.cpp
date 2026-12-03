#include <class_field_value_at_instance_type.h>

#include <cassert>

int main() {
  using M = ClassFieldValueAtInstanceType;
  assert(M::m == 1);
  return 0;
}
