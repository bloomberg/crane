#include "unit_action_variable_polymorphic_argument.h"

uint64_t UnitActionVariablePolymorphicArgument::t() {
  crane::fn<std::monostate()> w = []() {
    std::cout << "a";
    return std::monostate{};
  };
  pick<crane::fn<std::monostate()>>(true, std::move(w),
                                    []() { return std::monostate{}; })();
  return 1;
}

uint64_t UnitActionVariablePolymorphicArgument::t_param() {
  twice([]() {
    std::cout << "a";
    return std::monostate{};
  });
  return 1;
}
