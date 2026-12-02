#include "concept_name_with_prime.h"

Bool_ ConceptNameWithPrime::NatOrd_::cmp(const Nat &n, const Nat &m) {
  return n.eqb(m);
}
