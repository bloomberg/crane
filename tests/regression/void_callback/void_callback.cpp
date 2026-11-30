#include "void_callback.h"

void VoidCallback::print_nat(uint64_t) {}

void VoidCallback::test_for_each_m() {
  for_each_m(
      [](uint64_t) {
        std::cout << std::string("item") << '\n';
        return std::monostate{};
      },
      List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())));
}

void VoidCallback::side_effect_pure(uint64_t _x) { print_nat(_x); }

void VoidCallback::void_in_match(bool b) {
  if (b) {
    print_nat(UINT64_C(1));
  } else {
    print_nat(UINT64_C(2));
  }
}

std::optional<std::monostate> VoidCallback::void_option(bool b) {
  if (b) {
    return std::make_optional<std::monostate>([]() {
      print_nat(UINT64_C(1));
      return std::monostate{};
    }());
  }
  return std::optional<std::monostate>();
}
