#pragma once
/// @file
/// Crane bug: `f` passes its function parameter on in one recursive call and a
/// new lambda in another, which is an argument of the first. The parameter is a
/// template parameter, `F &&`, so each instantiation makes a closure type that
/// needs another. With the lambda in a call that is no such argument, the
/// parameter is a `crane::fn`. Expected: compiles; `t = 23`. Actual: "recursive
/// template instantiation exceeded maximum depth of 1024". Found by Ephyra
/// (FZ_ADT).

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct RecursiveCallArgumentLambdaTemplateDepth {
  struct tree {
    // TYPES
    struct Leaf {
      uint64_t a0;
    };

    struct Node {
      std::shared_ptr<tree> a0;
      std::shared_ptr<tree> a1;
    };

    using variant_t = std::variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(std::move(_v)) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree leaf(uint64_t a0) { return tree(Leaf{a0}); }

    static tree node(crane::shared_child_slot<tree> a0,
                     crane::shared_child_slot<tree> a1) {
      return tree(Node{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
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

    tree(const tree &) = default;
    tree &operator=(const tree &) = default;
    tree(tree &&) = default;
    tree &operator=(tree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P tree_rect(F &&leaf, G &&node, const tree &t0) {
    if (std::holds_alternative<tree::Leaf>(t0.v())) {
      const auto &[n] = std::get<tree::Leaf>(t0.v());
      return leaf(n);
    } else {
      const auto &[t1, t2] = std::get<tree::Node>(t0.v());
      return node(*t1, tree_rect<P>(leaf, node, *t1), *t2,
                  tree_rect<P>(leaf, node, *t2));
    }
  }

  template <typename P, typename F, typename G>
  static P tree_rec(F &&leaf, G &&node, const tree &t0) {
    return tree_rect<P>(leaf, node, t0);
  }

  static uint64_t sum(const tree &t0);

  template <typename F> static tree f(const tree &t0, F &&g, const tree &a) {
    if (std::holds_alternative<tree::Leaf>(t0.v())) {
      return tree::node(g(true), a);
    }
    const auto &[l, r] = std::get<tree::Node>(t0.v());
    return f(*l, g, f(*r, [=, t0 = t0](bool) { return t0; }, a));
  }

  static inline const uint64_t t = sum(f(
      tree::node(tree::leaf(1), tree::node(tree::leaf(2), tree::leaf(3))),
      [](bool) { return tree::leaf(5); },
      tree::leaf(7)));
};
