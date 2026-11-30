#include "inductive_in_module.h"

uint64_t
InductiveInModule::Inner::color_to_nat(InductiveInModule::Inner::Color c) {
  switch (c) {
  case Color::RED: {
    return 0;
  }
  case Color::GREEN: {
    return 1;
  }
  case Color::BLUE: {
    return 2;
  }
  default:
    std::unreachable();
  }
}
