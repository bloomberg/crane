#include "module_type_enum_in_parameter.h"

ModuleTypeEnumInParameter::Impl::t
ModuleTypeEnumInParameter::Impl::paint(ModuleTypeEnumInParameter::Impl::Color c,
                                       uint64_t n) {
  switch (c) {
  case Color::RED: {
    return n + 1;
  }
  case Color::GREEN: {
    return n + 2;
  }
  case Color::BLUE: {
    return n + 3;
  }
  default:
    std::unreachable();
  }
}
