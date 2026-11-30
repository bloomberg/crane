#include "instance_op_coercion_position.h"

InstanceOpCoercionPosition::M3_2::t
InstanceOpCoercionPosition::M3_2::op(bool u18, bool v19) {
  return mon_bool::mop(
      [&]() {
        InstanceOpCoercionPosition::M3_2::t x20 = u18;
        return x20;
      }(),
      v19);
}
