#include "assoc_type_erased_at_call_site.h"

Nat AssocTypeErasedAtCallSite::tag_of(const std::pair<Nat, List<Nat>> &,
                                      const std::pair<Nat, prov> &x0_) {
  return x0_.first;
}

Nat AssocTypeErasedAtCallSite::go(const Nat &) {
  return tag_of(PointerV<IPZ>::null(), PointerV<IPZ>::null());
}
