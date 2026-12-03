#include "instance_struct_after_module.h"

uint64_t InstanceStructAfterModuleRuntime::size_bool(bool b) {
  if (b) {
    return 1;
  }
  return 0;
}

uint64_t InstanceStructAfterModuleRuntime::f(const E<i::T> &x) {
  const auto &[t] = x;
  return i::size(t);
}
