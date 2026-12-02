#include "prod_snd_projection.h"

uint64_t ProdSndProjection::depth(const ProdSndProjection::t &x) {
  if (std::holds_alternative<ProdSndProjection::t::L>(x.v())) {
    return 0;
  } else {
    const auto &[p] = std::get<ProdSndProjection::t::N>(x.v());
    return depth(p->second) + 1;
  }
}
