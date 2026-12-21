#include "dependent_elim_stdexcept_probe.h"

void
DependentElimStdexceptProbe::get_present(DependentElimStdexceptProbe::Avail a) {
  switch (a) {
  case Avail::PRESENT: {
    break;
  }
  case Avail::ABSENT: {
    throw std::logic_error("unreachable");
    break;
  }
  default:
    std::unreachable();
  }
}
