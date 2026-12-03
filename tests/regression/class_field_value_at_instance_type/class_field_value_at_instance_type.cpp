#include "class_field_value_at_instance_type.h"

uint64_t ClassFieldValueAtInstanceType::f(Op x) {
  switch (x) {
  case Op::A: {
    return 0;
  }
  case Op::B: {
    return 1;
  }
  default:
    std::unreachable();
  }
}

uint64_t ClassFieldValueAtInstanceType::g(const E<i::T> &x) {
  const auto &[t] = x;
  return f(t);
}
