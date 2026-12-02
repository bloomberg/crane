#pragma once
/// @file

#include <cstdint>
#include <utility>

struct CtorEscapeCollision {
  enum class Item { D_, D_0, D_P, D_P0, D_P1, D_P2 };

  template <typename P>
  static P item_rect(P f, P f0, P f1, P f2, P f3, P f4, Item i) {
    switch (i) {
    case Item::D_: {
      return f;
    }
    case Item::D_0: {
      return f0;
    }
    case Item::D_P: {
      return f1;
    }
    case Item::D_P0: {
      return f2;
    }
    case Item::D_P1: {
      return f3;
    }
    case Item::D_P2: {
      return f4;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P item_rec(P f, P f0, P f1, P f2, P f3, P f4, Item i) {
    return item_rect<P>(std::move(f), std::move(f0), std::move(f1),
                        std::move(f2), std::move(f3), std::move(f4), i);
  }

  static uint64_t tag(Item x);
  static inline const uint64_t t =
      tag(Item::D_) + tag(Item::D_0) + tag(Item::D_P) + tag(Item::D_P0) +
      tag(Item::D_P1) + tag(Item::D_P2);
};
