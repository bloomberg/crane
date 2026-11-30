#include "cotree.h"

Cotree::colist<uint64_t> Cotree::nats(uint64_t n) {
  return colist<uint64_t>::lazy_(
      [=]() mutable -> typename Cotree::colist<uint64_t>::Cocons {
        return {n, nats((n + 1))};
      });
}

Cotree::colist<uint64_t> Cotree::binary_children(uint64_t n) {
  return colist<uint64_t>::cocons(
      2 * n + 1,
      colist<uint64_t>::cocons(2 * n + 2, colist<uint64_t>::conil()));
}
