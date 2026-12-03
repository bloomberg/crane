#include "point_free_fix_binder_untyped.h"

std::optional<Tree<nat_params::base>> go(const Tree<nat_params::base> &t) {
  return Denote::freeze<c4n, c3n, c2n, c1n, nat_params, Nat>(t);
}
