#pragma once
/// @file
/// A function emitted as a method of its inductive's struct keeps clear of the
/// members that struct generates: `clone`, and the factory `leaf` of
/// constructor `Leaf`. Under separate extraction the method registry is built
/// once for the whole program, before the units, and each unit must still be
/// told which constants are methods.

#include "crane_fn.h"
#include "small_vector.h"
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

namespace SepExtMethodNameClash {
struct Tree {
  // TYPES
  struct Leaf {};

  struct Node {
    std::shared_ptr<Tree> a0;
    uint64_t a1;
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

  static Tree node(crane::shared_child_slot<Tree> a0, uint64_t a1,
                   crane::shared_child_slot<Tree> a2) {
    return Tree(Node{a0.take(), a1, a2.take()});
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

  uint64_t clone0() const;
  uint64_t leaf0() const;
};

[[gnu::used]] inline const Tree sample =
    Tree::node(Tree::node(Tree::leaf(), 1, Tree::leaf()), 2,
               Tree::node(Tree::leaf(), 3, Tree::leaf()));
extern const uint64_t total;
} // namespace SepExtMethodNameClash
