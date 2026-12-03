#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct ForwardSpecAscii {
  struct node {
    // TYPES
    struct ANode {
      uint64_t a0;
    };

    struct BNode {
      uint64_t a0;
    };

    using variant_t = std::variant<ANode, BNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    node() {}

    explicit node(ANode _v) : v_(std::move(_v)) {}

    explicit node(BNode _v) : v_(std::move(_v)) {}

    static node anode(uint64_t a0) { return node(ANode{a0}); }

    static node bnode(uint64_t a0) { return node(BNode{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &>
  static P node_rect(F &&aNode, G &&bNode, const node &n) {
    if (std::holds_alternative<node::ANode>(n.v())) {
      const auto &[n0] = std::get<node::ANode>(n.v());
      return aNode(n0);
    } else {
      const auto &[n0] = std::get<node::BNode>(n.v());
      return bNode(n0);
    }
  }

  template <typename P, typename F, typename G>
  static P node_rec(F &&aNode, G &&bNode, const node &n) {
    return node_rect<P>(aNode, bNode, n);
  }

  static uint64_t helper_nat(uint64_t n);
  static uint64_t bump_node(const node &x);
  static inline const uint64_t t = bump_node(node::anode(2));
};
