#include "local_effect_function_type_anomaly.h"

uint64_t LocalEffectFunctionTypeAnomaly::t() {
  crane::fn<uint64_t(uint64_t)> f = [](uint64_t n) {
    std::cout << "x";
    return n;
  };
  uint64_t x = f(UINT64_C(2));
  uint64_t y = f(UINT64_C(3));
  return x + y;
}
