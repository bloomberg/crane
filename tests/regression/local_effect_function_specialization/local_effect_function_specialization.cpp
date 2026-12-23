#include "local_effect_function_specialization.h"

std::string LocalEffectFunctionSpecialization::ys(uint64_t n) {
  if (n == 0) {
    return "x";
  }
  uint64_t k = n - 1;
  return (ys(k) + "y").substr(0, 16777211);
}

uint64_t LocalEffectFunctionSpecialization::t() {
  crane::fn<void(uint64_t)> act = [](uint64_t n) {
    std::cout << ys(n);
    return std::monostate{};
  };
  act(UINT64_C(0));
  act(UINT64_C(1));
  return 1;
}
