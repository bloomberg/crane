#include "action_answering_function_argument.h"

uint64_t ActionAnsweringFunctionArgument::t() {
  return ap<uint64_t, uint64_t>(
      [](std::monostate) {
        std::cout << "x";
        return [](uint64_t x) { return x + 1; };
      },
      [](std::monostate) {
        std::cout << "y";
        return UINT64_C(2);
      });
}
