#include "shared_variant_reuse.h"

SharedVariantReuse::tree
SharedVariantReuse::insert(uint64_t k, uint64_t v, SharedVariantReuse::tree t) {
  // Reuse the matched cell in place when this is its only owner; otherwise
  // rebuild.
  if (t.v().index() == 1) {
    if (t.v().unique()) {
      SharedVariantReuse::tree l =
          std::move(*crane::get<SharedVariantReuse::tree::Node>(t.v_mut()).a0);
      uint64_t k_ =
          std::move(crane::get<SharedVariantReuse::tree::Node>(t.v_mut()).a1);
      uint64_t v_ =
          std::move(crane::get<SharedVariantReuse::tree::Node>(t.v_mut()).a2);
      SharedVariantReuse::tree r =
          std::move(*crane::get<SharedVariantReuse::tree::Node>(t.v_mut()).a3);
      if (k < k_) {
        return tree::node_crane_reuse(std::move(t), insert(k, v, std::move(l)),
                                      k_, v_, std::move(r));
      }
      if (k_ < k) {
        return tree::node_crane_reuse(std::move(t), std::move(l), k_, v_,
                                      insert(k, v, std::move(r)));
      }
      return tree::node_crane_reuse(std::move(t), std::move(l), k, v,
                                    std::move(r));
    }
    if (crane::holds_alternative<SharedVariantReuse::tree::Leaf>(t.v())) {
      return tree::node(tree::leaf(), k, v, tree::leaf());
    } else {
      const auto &[l, k_, v_, r] =
          crane::get<SharedVariantReuse::tree::Node>(t.v());
      if (k < k_) {
        return tree::node(insert(k, v, *l), k_, v_, *r);
      }
      return k_ < k ? tree::node(*l, k_, v_, insert(k, v, *r))
                    : tree::node(*l, k, v, *r);
    }
  } else {
    if (crane::holds_alternative<SharedVariantReuse::tree::Leaf>(t.v())) {
      return tree::node(tree::leaf(), k, v, tree::leaf());
    } else {
      const auto &[l, k_, v_, r] =
          crane::get<SharedVariantReuse::tree::Node>(t.v());
      if (k < k_) {
        return tree::node(insert(k, v, *l), k_, v_, *r);
      }
      return k_ < k ? tree::node(*l, k_, v_, insert(k, v, *r))
                    : tree::node(*l, k, v, *r);
    }
  }
}

SharedVariantReuse::lst SharedVariantReuse::bump(SharedVariantReuse::lst l) {
  // Reuse the matched cell in place when this is its only owner; otherwise
  // rebuild.
  if (l.v().index() == 1) {
    if (l.v().unique()) {
      uint64_t x =
          std::move(crane::get<SharedVariantReuse::lst::Cons>(l.v_mut()).a0);
      SharedVariantReuse::lst xs =
          std::move(*crane::get<SharedVariantReuse::lst::Cons>(l.v_mut()).a1);
      return lst::cons_crane_reuse(std::move(l), x + 1, bump(std::move(xs)));
    }
    if (crane::holds_alternative<SharedVariantReuse::lst::Nil>(l.v())) {
      return lst::nil();
    } else {
      const auto &[x, xs] = crane::get<SharedVariantReuse::lst::Cons>(l.v());
      return lst::cons(x + 1, bump(*xs));
    }
  } else {
    if (crane::holds_alternative<SharedVariantReuse::lst::Nil>(l.v())) {
      return lst::nil();
    } else {
      const auto &[x, xs] = crane::get<SharedVariantReuse::lst::Cons>(l.v());
      return lst::cons(x + 1, bump(*xs));
    }
  }
}
