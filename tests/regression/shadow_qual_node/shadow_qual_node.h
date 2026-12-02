#pragma once
/// @file

#include <utility>

struct ShadowQualNode {
  struct Node {
    enum class Shadow { TAG };

    template <typename P> static P shadow_rect(P f) { return f; }

    template <typename P> static P shadow_rec(P f) {
      return shadow_rect<P>(std::move(f));
    }
  };

  static Node::Shadow id();
  static inline const Node::Shadow t = id();
};
