#include "gadt_index_erasure.h"

crane::obj GadtIndexErasure::eval(const GadtIndexErasure::expr &e) {
  if (std::holds_alternative<GadtIndexErasure::expr::Lit>(e.v())) {
    const auto &[n] = std::get<GadtIndexErasure::expr::Lit>(e.v());
    return n;
  } else if (std::holds_alternative<GadtIndexErasure::expr::Bl>(e.v())) {
    const auto &[b] = std::get<GadtIndexErasure::expr::Bl>(e.v());
    return b;
  } else if (std::holds_alternative<GadtIndexErasure::expr::Ite>(e.v())) {
    const auto &[c, t, f] = std::get<GadtIndexErasure::expr::Ite>(e.v());
    return crane::any_cast<bool>(eval(*c)) ? eval(*t) : eval(*f);
  } else {
    const auto &[a, b] = std::get<GadtIndexErasure::expr::Pair>(e.v());
    return std::make_pair(crane::obj(eval(*a)), crane::obj(eval(*b)));
  }
}

List<uint64_t>
GadtIndexErasure::evalAll(const List<GadtIndexErasure::expr> &l) {
  return l.template map<uint64_t>([](GadtIndexErasure::expr _ue0) {
    return crane::any_cast<uint64_t>(eval(_ue0));
  });
}
