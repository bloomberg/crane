#pragma once
/// @file

#include <utility>

struct ShadowQualNode {
  struct Node {
    enum class Shadow { TAG };

    template <typename P> static P shadow_rect(P tag) { return tag; }

    template <typename P> static P shadow_rec(P tag) {
      return shadow_rect<P>(std::move(tag));
    }
  };

  static Node::Shadow id();
  static inline const Node::Shadow t = id();
};
