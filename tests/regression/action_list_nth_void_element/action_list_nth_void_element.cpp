#include "action_list_nth_void_element.h"

void ActionListNthVoidElement::choose(uint64_t n) {
  ListDef::nth<crane::fn<void(std::monostate)>>(
      n,
      List<crane::fn<void(std::monostate)>>::cons(
          [](std::monostate) {
            std::cout << "x";
            return std::monostate{};
          },
          List<crane::fn<void(std::monostate)>>::cons(
              [](std::monostate) {
                std::cout << "y";
                return std::monostate{};
              },
              List<crane::fn<void(std::monostate)>>::nil())),
      [](std::monostate) { return std::monostate{}; })(std::monostate{});
}

uint64_t ActionListNthVoidElement::t() {
  choose(1);
  return 1;
}
