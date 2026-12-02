#include "folded_inductive_not_capitalized.h"

Helper::Dval Helper::mk(const Nat &n) { return Dval::dv_nat(n); }

Helper::Dval FoldedInductiveNotCapitalized::go(const Nat &n) {
  return Helper::mk(n);
}
