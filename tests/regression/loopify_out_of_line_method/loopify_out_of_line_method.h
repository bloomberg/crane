#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct Forest;
struct tree;
struct forest;

/// A method its struct only declares, defined after the struct, is loopified as
/// one defined inside it. tree and forest are a mutual group at the top level,
/// so a member naming a struct of the group is written after the whole group:
/// depth, a method of tree, is declared in `Tree` and defined after it. Loopify
/// transformed the methods it found in the struct and never looked at a
/// definition written out of line, so depth kept recursing in C++, one stack
/// frame per node, though every other method of the struct was a loop. A
/// million nodes overflow the stack without the fix.
struct Tree {
  // TYPES
  struct Leaf {};

  struct Node {
    std::shared_ptr<Forest> a0;
    std::shared_ptr<Tree> a1;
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

  static Tree leaf();
  static Tree node(Forest a0, crane::shared_child_slot<Tree> a1);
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

struct Forest {
  // TYPES
  struct Bare {};

  struct Grove {
    std::shared_ptr<Tree> a0;
    std::shared_ptr<Forest> a1;
  };

  using variant_t = std::variant<Bare, Grove>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Forest() {}

  explicit Forest(Bare _v) : v_(_v) {}

  explicit Forest(Grove _v) : v_(std::move(_v)) {}

  static Forest bare();
  static Forest grove(Tree a0, crane::shared_child_slot<Forest> a1);
  // MANIPULATORS
  ~Forest();
  Forest(const Forest &) = default;
  Forest &operator=(const Forest &) = default;
  Forest(Forest &&) = default;
  Forest &operator=(Forest &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

inline Tree Tree::leaf() { return Tree(Leaf{}); }

inline Tree Tree::node(Forest a0, crane::shared_child_slot<Tree> a1) {
  return Tree(Node{std::make_shared<Forest>(std::move(a0)), a1.take()});
}

inline Tree::~Tree() {
  // Release the children this node alone owns in a loop, not recursively, so a
  // deep value cannot overflow the stack.
  crane::small_vector<crane::obj> _stack = {};
  auto _drain_self = [&](variant_t &_v) {
    if (auto *_alt = std::get_if<Node>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        _stack.push_back(std::move(_alt->a0));
      }
      if (_alt->a1 && _alt->a1.use_count() == 1) {
        _stack.push_back(std::move(_alt->a1));
      }
    }
  };
  _drain_self(v_mut());
  while (!_stack.empty()) {
    auto _cur = std::move(_stack.back());
    _stack.pop_back();
    if (auto *_sp = crane::any_cast<std::shared_ptr<Tree>>(&_cur)) {
      if (*_sp && _sp->use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        _drain_self((*_sp)->v_mut());
      }
    } else {
      if (auto *_sp = crane::any_cast<std::shared_ptr<Forest>>(&_cur)) {
        if (*_sp && _sp->use_count() == 1) {
          auto &_pv = (*_sp)->v_mut();
          if (auto *_alt = std::get_if<Forest::Grove>(&_pv)) {
            if (_alt->a0 && _alt->a0.use_count() == 1) {
              _stack.push_back(std::move(_alt->a0));
            }
            if (_alt->a1 && _alt->a1.use_count() == 1) {
              _stack.push_back(std::move(_alt->a1));
            }
          }
        }
      }
    }
  }
}

inline uint64_t Tree::depth() const {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  const Tree *cur = this;
  while (true) {
    auto &&_sv = *cur;
    if (std::holds_alternative<Tree::Leaf>(_sv.v())) {
      uint64_t _result = 0;
      while (_pending != 0) {
        ++_result;
        --_pending;
      }
      return _result;
    } else {
      const auto &[_, r] = std::get<Tree::Node>(_sv.v());
      ++_pending;
      cur = r.get();
    }
  }
}

inline Forest Forest::bare() { return Forest(Bare{}); }

inline Forest Forest::grove(Tree a0, crane::shared_child_slot<Forest> a1) {
  return Forest(Grove{std::make_shared<Tree>(std::move(a0)), a1.take()});
}

inline Forest::~Forest() {
  // Release the children this node alone owns in a loop, not recursively, so a
  // deep value cannot overflow the stack.
  crane::small_vector<crane::obj> _stack = {};
  auto _drain_self = [&](variant_t &_v) {
    if (auto *_alt = std::get_if<Grove>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        _stack.push_back(std::move(_alt->a0));
      }
      if (_alt->a1 && _alt->a1.use_count() == 1) {
        _stack.push_back(std::move(_alt->a1));
      }
    }
  };
  _drain_self(v_mut());
  while (!_stack.empty()) {
    auto _cur = std::move(_stack.back());
    _stack.pop_back();
    if (auto *_sp = crane::any_cast<std::shared_ptr<Forest>>(&_cur)) {
      if (*_sp && _sp->use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        _drain_self((*_sp)->v_mut());
      }
    } else {
      if (auto *_sp = crane::any_cast<std::shared_ptr<Tree>>(&_cur)) {
        if (*_sp && _sp->use_count() == 1) {
          auto &_pv = (*_sp)->v_mut();
          if (auto *_alt = std::get_if<Tree::Node>(&_pv)) {
            if (_alt->a0 && _alt->a0.use_count() == 1) {
              _stack.push_back(std::move(_alt->a0));
            }
            if (_alt->a1 && _alt->a1.use_count() == 1) {
              _stack.push_back(std::move(_alt->a1));
            }
          }
        }
      }
    }
  }
}
