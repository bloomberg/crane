#include "dependent_elim_stdexcept_probe.h"

void
DependentElimStdexceptProbe::get_present(DependentElimStdexceptProbe::Avail a) {
  switch (a) {
  case Avail::PRESENT: {
    return;
  }
  case Avail::ABSENT: {
    crane::any_cast<Unit>(
        ([]() -> crane::obj { throw std::logic_error("unreachable"); })());
    return;
  }
  default:
    std::unreachable();
  }
}
