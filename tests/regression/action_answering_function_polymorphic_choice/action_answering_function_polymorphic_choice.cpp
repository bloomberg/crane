#include "action_answering_function_polymorphic_choice.h"

uint64_t ActionAnsweringFunctionPolymorphicChoice::t() {
  crane::fn<uint64_t(uint64_t)> f =
      pick<crane::fn<crane::fn<uint64_t(uint64_t)>()>>(
          true,
          []() {
            std::cout << "a";
            return [](uint64_t x) { return x + 1; };
          },
          []() {
            return [](uint64_t) { return UINT64_C(1); };
          })();
  return f(UINT64_C(3));
}
