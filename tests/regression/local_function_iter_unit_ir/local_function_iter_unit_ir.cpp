#include "local_function_iter_unit_ir.h"

uint64_t LocalFunctionIterUnitIr::t() {
  crane::fn<std::monostate(uint64_t)> f = [](uint64_t x) {
    return itree_iter(
        [](uint64_t k) -> Sum<uint64_t, std::monostate> {
          if (k == 0) {
            return Sum<uint64_t, std::monostate>::inr(std::monostate{});
          }
          uint64_t k0 = k - 1;
          std::cout << "q";
          return Sum<uint64_t, std::monostate>::inl(k0);
        },
        x);
  };
  f(UINT64_C(2));
  return 1;
}
