#pragma once
/// @file

#include <utility>

struct QualifiedShadowAscii {
  struct Shadow {
    enum class shadow { MK };

    template <typename P> static P shadow_rect(P mk) { return mk; }

    template <typename P> static P shadow_rec(P mk) {
      return shadow_rect<P>(std::move(mk));
    }
  };

  static Shadow::shadow id_shadow();
  static inline const Shadow::shadow t = id_shadow();
};
