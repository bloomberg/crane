#pragma once
/// @file
/// A file-scope inductive `tree`, spelled `Tree`, in a separate extraction
/// whose other file `NestedLib` nests a struct `Tree` inside `Sub`. That nested
/// struct shadows nothing in this file, so this file's `Tree` is written as it
/// is, not qualified for global scope.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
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

  static Tree of(std::initializer_list<uint64_t> xs) {
    Tree l = Tree::leaf();
    for (auto &x : xs) {
      l = Tree::node(std::move(l), x);
    }
    return l;
  }

  // MANIPULATORS
  ~Tree() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Tree> {
      if (auto *_alt = std::get_if<Node>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Tree> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Tree(const Tree &) = default;
  Tree &operator=(const Tree &) = default;
  Tree(Tree &&) = default;
  Tree &operator=(Tree &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  uint64_t depth() const {
    std::size_t _pending = 0;
    const Tree *cur = this;
    while (const auto *n = std::get_if<Node>(&cur->v())) {
      const auto &[t_, _] = *n;
      ++_pending;
      cur = t_.get();
    }
    return _pending;
  }
};

[[gnu::used]] inline const Tree sample =
    Tree::node(Tree::node(Tree::leaf(), 1), 2);
const uint64_t total = sample.depth() + (UINT64_C(0) + 1);
} // namespace SepExtNestedStructName
