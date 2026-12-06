#include "field_of_option_value.h"

List<uint64_t>
FieldOfOptionValue::g(const std::optional<FieldOfOptionValue::r> &o) {
  return o.has_value() ? List<uint64_t>::cons((*o).f, List<uint64_t>::nil())
                       : List<uint64_t>::nil();
}
