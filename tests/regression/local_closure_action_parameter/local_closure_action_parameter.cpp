#include "local_closure_action_parameter.h"

uint64_t LocalClosureActionParameter::t() {
  crane::fn<void(crane::fn<void(std::monostate)>)> w =
      [](const crane::fn<void(std::monostate)> &m) {
        m(std::monostate{});
        m(std::monostate{});
        return std::monostate{};
      };
  w([](std::monostate) {
    std::cout << "x";
    return std::monostate{};
  });
  return 1;
}
