#pragma once
/// @file
/// A tree carrying operators; see `SepExtLoopifyUnrequestedInductive`.

#include "crane_fn.h"
#include "small_vector.h"
#include <memory>
#include <utility>
#include <variant>

#include "SepExtLoopifyOps.h"

namespace SepExtLoopifyTree {
struct Tree {
  // TYPES
  struct Leaf {};

  struct Node {
    SepExtLoopifyOps::Op a0;
    std::shared_ptr<Tree> a1;
    std::shared_ptr<Tree> a2;
  };

  using variant_t = std::variant<Leaf, Node>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Tree() {}

  explicit Tree(Leaf _v) : v_(_v) {}

  explicit Tree(Node _v) : v_(std::move(_v)) {}

  static Tree leaf() { return Tree(Leaf{}); }

  static Tree node(SepExtLoopifyOps::Op a0, crane::shared_child_slot<Tree> a1,
                   crane::shared_child_slot<Tree> a2) {
    return Tree(Node{a0, a1.take(), a2.take()});
  }

  // MANIPULATORS
  ~Tree();
  Tree(const Tree &) = default;
  Tree &operator=(const Tree &) = default;
  Tree(Tree &&) = default;
  Tree &operator=(Tree &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};
} // namespace SepExtLoopifyTree
