#include "type_level_tuple_fixpoint.h"

Nat TypeLevelTupleFixpoint::fst3(
    const std::pair<Nat, std::pair<Nat, std::pair<Nat, std::monostate>>> &x0_) {
  return x0_.first;
}
