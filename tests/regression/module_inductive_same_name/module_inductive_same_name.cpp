#include "module_inductive_same_name.h"

/// A submodule containing an inductive of the same name.  A C++ member may
/// not share its enclosing class's name, so the module is emitted as
/// struct Color_Mod holding enum class Color.
uint64_t ModuleInductiveSameName::Color_Mod::v(
    ModuleInductiveSameName::Color_Mod::Color c) {
  switch (c) {
  case Color::R: {
    return 1;
  }
  case Color::G: {
    return 2;
  }
  default:
    std::unreachable();
  }
}

uint64_t ModuleInductiveSameName::run(uint64_t k) {
  return Color_Mod::v(Color_Mod::Color::R) + k;
}
