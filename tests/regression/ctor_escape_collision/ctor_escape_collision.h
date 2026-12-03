#pragma once
/// @file

#include <cstdint>
#include <utility>

struct CtorEscapeCollision {
  enum class Item { D_, D_0, D_P, D_P0, D_P1, D_P2 };

  template <typename P>
  static P item_rect(P d_, P d_0, P d_p, P d_p0, P d_p1, P d_p2, Item i) {
    switch (i) {
    case Item::D_: {
      return d_;
    }
    case Item::D_0: {
      return d_0;
    }
    case Item::D_P: {
      return d_p;
    }
    case Item::D_P0: {
      return d_p0;
    }
    case Item::D_P1: {
      return d_p1;
    }
    case Item::D_P2: {
      return d_p2;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P item_rec(P d_, P d_0, P d_p, P d_p0, P d_p1, P d_p2, Item i) {
    return item_rect<P>(std::move(d_), std::move(d_0), std::move(d_p),
                        std::move(d_p0), std::move(d_p1), std::move(d_p2), i);
  }

  static uint64_t tag(Item x);
  static inline const uint64_t t =
      tag(Item::D_) + tag(Item::D_0) + tag(Item::D_P) + tag(Item::D_P0) +
      tag(Item::D_P1) + tag(Item::D_P2);
};
