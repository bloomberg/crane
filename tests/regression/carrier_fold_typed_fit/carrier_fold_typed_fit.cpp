#include "carrier_fold_typed_fit.h"

uint64_t CarrierFoldTypedFit::sum(const List<uint64_t> &l) {
  return msum<CarrierFoldTypedFit::nat_monoid>(l);
}
