#include "local_effect_function_type_anomaly.h"

uint64_t LocalEffectFunctionTypeAnomaly::t() {
  uint64_t x = t_crane_f(UINT64_C(2));
  uint64_t y = t_crane_f(UINT64_C(3));
  return x + y;
}
