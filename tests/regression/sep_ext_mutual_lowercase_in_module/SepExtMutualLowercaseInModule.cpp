#include "SepExtMutualLowercaseInModule.h"

namespace SepExtMutualLowercaseInModule {
uint64_t SepMutual::mt_obs(const SepMutual::Mterm &t) {
  if (std::holds_alternative<SepMutual::Mterm::MLit>(t.v())) {
    const auto &[n] = std::get<SepMutual::Mterm::MLit>(t.v());
    return n;
  } else {
    const auto &[a, l] = std::get<SepMutual::Mterm::MAdd>(t.v());
    return mt_obs(*a) + ml_obs(*l);
  }
}

uint64_t SepMutual::ml_obs(const SepMutual::Mlist &l) {
  if (std::holds_alternative<SepMutual::Mlist::MNil>(l.v())) {
    return 1;
  }
  const auto &[t, r0] = std::get<SepMutual::Mlist::MCons>(l.v());
  return mt_obs(*t) + ml_obs(*r0);
}
} // namespace SepExtMutualLowercaseInModule
