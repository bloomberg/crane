#include "eponymous_enum_module.h"

EponymousEnumModule::eponymousEnumModule
EponymousEnumModule::next(EponymousEnumModule::eponymousEnumModule c) {
  switch (c) {
  case eponymousEnumModule::RED: {
    return eponymousEnumModule::GREEN;
  }
  case eponymousEnumModule::GREEN: {
    return eponymousEnumModule::BLUE;
  }
  case eponymousEnumModule::BLUE: {
    return eponymousEnumModule::RED;
  }
  default:
    std::unreachable();
  }
}

bool EponymousEnumModule::is_red(EponymousEnumModule::eponymousEnumModule c) {
  switch (c) {
  case eponymousEnumModule::RED: {
    return true;
  }
  default: {
    return false;
  }
  }
}
