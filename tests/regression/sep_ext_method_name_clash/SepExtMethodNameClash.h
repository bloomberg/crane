#pragma once
/// @file
/// A function emitted as a method of its inductive's struct keeps clear of
/// the members that struct generates: clone, and the factory leaf of
/// constructor `Leaf`.  Under separate extraction the method registry is
/// built once for the whole program, before the units, and each unit must
/// still be told which constants are methods.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

namespace SepExtMethodNameClash {
struct Tree;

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
  ~Tree() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    if (std::holds_alternative<Leaf>(v_mut())) {
      return;
    }
    if (auto *_alt = std::get_if<Node>(&v_mut())) {
      if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
            (_alt->a2 && _alt->a2.use_count() == 1))) {
        return;
      }
    }
    crane::small_vector<std::shared_ptr<Tree>> _stack = {};
    auto _drain = [&](variant_t &_v) {
      if (auto *_alt = std::get_if<Node>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          _stack.push_back(std::move(_alt->a0));
        }
        if (_alt->a2 && _alt->a2.use_count() == 1) {
          _stack.push_back(std::move(_alt->a2));
        }
      }
    };
    _drain(v_mut());
    while (!_stack.empty()) {
      auto _cur = std::move(_stack.back());
      _stack.pop_back();
      if (_cur.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        _drain(_cur->v_mut());
      }
    }
  }

  Tree(const Tree &) = default;
  Tree &operator=(const Tree &) = default;
  Tree(Tree &&) = default;
  Tree &operator=(Tree &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  uint64_t clone0() const {
    const Tree *_self = this;

    // Explicit stack replaces the non-tail recursion of clone0: _call frames
    // are pending calls, _after frames resume a caller.
    struct _call {
      const Tree *_self;
    };

    struct _after_clone0_in_Node {
      uint64_t a1;
      const Tree *a2;
    };

    struct _after_clone0_in_Node_2 {
      uint64_t a1;
      uint64_t _tmp2;
    };

    using _frame =
        std::variant<_call, _after_clone0_in_Node, _after_clone0_in_Node_2>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const Tree *_self = _f._self;
        auto &&_sv = *_self;
        if (std::holds_alternative<typename Tree::Leaf>(_sv.v())) {
          _result = 0;
        } else {
          const auto &[a0, a1, a2] = std::get<typename Tree::Node>(_sv.v());
          _stack.emplace_back(_after_clone0_in_Node{a1, crane_raw(a2)});
          _stack.emplace_back(_call{crane_raw(a0)});
        }
      } else if (std::holds_alternative<_after_clone0_in_Node>(_popped)) {
        auto _f = std::move(std::get<_after_clone0_in_Node>(_popped));
        _stack.pop_back();
        uint64_t a1 = _f.a1;
        const Tree &a2 = *_f.a2;
        _stack.emplace_back(_after_clone0_in_Node_2{a1, _result});
        _stack.emplace_back(_call{_f.a2});
      } else {
        auto _f = std::move(std::get<_after_clone0_in_Node_2>(_popped));
        _stack.pop_back();
        uint64_t a1 = _f.a1;
        _result = _f._tmp2 + a1 + _result;
      }
    }
    return _result;
  }

  uint64_t leaf0() const {
    if (std::holds_alternative<typename Tree::Leaf>(this->v())) {
      return 1;
    } else {
      return 0;
    }
  }
};

[[gnu::used]] inline const Tree sample =
    Tree::node(Tree::node(Tree::leaf(), UINT64_C(1), Tree::leaf()), UINT64_C(2),
               Tree::node(Tree::leaf(), UINT64_C(3), Tree::leaf()));
const uint64_t total = sample.clone0() + sample.leaf0() + Tree::leaf().leaf0();
} // namespace SepExtMethodNameClash
