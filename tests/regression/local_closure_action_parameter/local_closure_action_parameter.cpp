#include "local_closure_action_parameter.h"

uint64_t LocalClosureActionParameter::t() {
  crane::fn<void(crane::fn<std::monostate()>)> w =
      [](const crane::fn<std::monostate()> &m) {
        m();
        m();
      };
  w([]() {
    std::cout << "x";
    return std::monostate{};
  });
  return 1;
}
