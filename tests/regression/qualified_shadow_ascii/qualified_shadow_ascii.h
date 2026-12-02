#pragma once
/// @file

#include <utility>

struct QualifiedShadowAscii {
  struct Shadow {
    enum class shadow { MK };

    template <typename P> static P shadow_rect(P f) { return f; }

    template <typename P> static P shadow_rec(P f) {
      return shadow_rect<P>(std::move(f));
    }
  };

  static Shadow::shadow id_shadow();
  static inline const Shadow::shadow t = id_shadow();
};
