#include "poly_nil_pair_type_erased.h"

String PolyNilPairTypeErased::f4(uint64_t n) {
  return f1<PolyNilPairTypeErased::sz_nat, uint64_t>(n);
}
