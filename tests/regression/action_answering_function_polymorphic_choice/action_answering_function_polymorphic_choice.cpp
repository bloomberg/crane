#include "action_answering_function_polymorphic_choice.h"

uint64_t ActionAnsweringFunctionPolymorphicChoice::t() {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pick_1 = crane::immortal(
      pick<crane::fn<crane::fn<uint64_t(uint64_t)>(std::monostate)>>(
          true,
          [](std::monostate) {
            std::cout << "a";
            return [](uint64_t x) { return x + 1; };
          },
          [](std::monostate) {
            return [](uint64_t) { return UINT64_C(1); };
          }));
  crane::fn<uint64_t(uint64_t)> f = pick_1(std::monostate{});
  return f(UINT64_C(3));
}
