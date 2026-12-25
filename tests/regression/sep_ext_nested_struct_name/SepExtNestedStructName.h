#pragma once
/// @file
/// A file-scope inductive `tree`, spelled `Tree`, in a separate extraction
/// whose other file `NestedLib` nests a struct `Tree` inside `Sub`. That nested
/// struct shadows nothing in this file, so this file's `Tree` is written as it
/// is, not qualified for global scope.

#include "crane_fn.h"
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <utility>
#include <variant>

namespace SepExtNestedStructName {
struct Tree {
  // TYPES
  struct Leaf {};

  struct Node {
    std::shared_ptr<Tree> a0;
    uint64_t a1;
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

  static Tree node(crane::shared_child_slot<Tree> a0, uint64_t a1) {
    return Tree(Node{a0.take(), a1});
  }

  static Tree of(std::initializer_list<uint64_t> xs);
  // MANIPULATORS
  ~Tree();
  Tree(const Tree &) = default;
  Tree &operator=(const Tree &) = default;
  Tree(Tree &&) = default;
  Tree &operator=(Tree &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  uint64_t depth() const;
};

[[gnu::used]] inline const Tree sample =
    Tree::node(Tree::node(Tree::leaf(), 1), 2);
extern const uint64_t total;
} // namespace SepExtNestedStructName
