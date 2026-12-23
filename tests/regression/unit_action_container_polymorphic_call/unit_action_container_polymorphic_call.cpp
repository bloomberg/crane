#include "unit_action_container_polymorphic_call.h"

uint64_t UnitActionContainerPolymorphicCall::t() {
  List<std::monostate> l = seqM<std::monostate>(
      List<crane::fn<std::monostate(std::monostate)>>::cons(
          [](std::monostate) {
            std::cout << "a";
            return std::monostate{};
          },
          List<crane::fn<std::monostate(std::monostate)>>::cons(
              [](std::monostate) {
                std::cout << "b";
                return std::monostate{};
              },
              List<crane::fn<std::monostate(std::monostate)>>::nil())));
  return l.length();
}

uint64_t UnitActionContainerPolymorphicCall::t_option() {
  run<std::monostate>(
      std::make_optional<crane::fn<std::monostate(std::monostate)>>(
          crane::fn<std::monostate(std::monostate)>([](std::monostate) {
            std::cout << "a";
            return std::monostate{};
          })),
      [](std::monostate) { return std::monostate{}; });
  return 1;
}
