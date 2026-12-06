#include <field_of_option_value.h>

#include <cassert>

int main() {
  using M = FieldOfOptionValue;
  assert(M::m == 1);
  return 0;
}
