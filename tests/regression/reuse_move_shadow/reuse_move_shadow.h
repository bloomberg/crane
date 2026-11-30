#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct ReuseMoveShadow {
  /// Define `node` FIRST so it gets variant index 0 and the reuse
  /// optimization picks the `node` branch via <tt>List\.hd
  /// reuse_candidates</tt>.
  struct tree {
    // TYPES
    struct Node {
      uint64_t a0;
      std::shared_ptr<tree> a1;
      std::shared_ptr<tree> a2;
    };

    struct Leaf {};

    using variant_t = std::variant<Node, Leaf>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    explicit tree(Leaf _v) : v_(_v) {}

    static tree node(uint64_t a0, crane::shared_child_slot<tree> a1,
                     crane::shared_child_slot<tree> a2) {
      return tree(Node{a0, a1.take(), a2.take()});
    }

    static tree leaf() { return tree(Leaf{}); }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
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

    tree(const tree &) = default;
    tree &operator=(const tree &) = default;
    tree(tree &&) = default;
    tree &operator=(tree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename F0>
  static T1 tree_rect(F0 &&f, T1 f0, const tree &t) {
    if (std::holds_alternative<typename tree::Node>(t.v())) {
      const auto &[a0, a1, a2] = std::get<typename tree::Node>(t.v());
      return f(a0, *a1, tree_rect<T1>(f, f0, *a1), *a2,
               tree_rect<T1>(f, f0, *a2));
    } else {
      return f0;
    }
  }

  template <typename T1, typename F0>
  static T1 tree_rec(F0 &&f, T1 f0, const tree &t) {
    return tree_rect<T1>(f, std::move(f0), t);
  }

  static uint64_t tree_sum(const tree &t);
  /// BUG: The reuse branch does not shift `move_dead_after` or
  /// `move_owned_vars` when pushing pattern variables.
  ///
  /// In ReuseMoveShadow::dup_left, the parameter @p t is at de Bruijn index 2,
  /// and is owned
  /// (escapes in the `else` branch).  After pushing 3 pattern variables
  /// (v at 1, l at 2, r at 3), the pattern variable `l` lands at index 2 —
  /// colliding with the un-shifted index for @p t in `move_dead_after` and
  /// `move_owned_vars`.
  ///
  /// The non-reuse path correctly calls `with_shifted_move_tracking` which
  /// shifts both sets by `n_pat_vars` and clears `move_dead_after`.  But the
  /// reuse path (lines ~4537-4602 in translation.ml) calls
  /// `process_match_pattern_vars` WITHOUT shifting.
  ///
  /// Since `l` appears TWICE in the body (`node v l l`), the assign loop
  /// generates `gen_expr body_env (MLrel 2)` for each.  Both checks hit
  /// `move_dead_after` and `move_owned_vars` at index 2 (thinking it refers to
  /// the dead/owned @p t), so both emit `std::move(l)`:
  ///
  /// _rf.d_a1 = std::move(l);   // l moved, now null
  /// _rf.d_a2 = std::move(l);   // l is null!  assigns null
  ///
  /// The returned tree has `d_a2 = nullptr`.  Traversing the right subtree
  /// crashes with a null-pointer dereference.
  static tree dup_left(const tree &t, bool b);
  /// test1: `dup_left (node 10 (node 1 leaf leaf) (node 2 leaf leaf)) true`
  /// Expected result: `node 10 (node 1 leaf leaf) (node 1 leaf leaf)`
  /// tree_sum = 10 + 1 + 0 + 0 + 1 + 0 + 0 = 12
  /// BUG: right subtree is null -\> crash in tree_sum.
  static inline const uint64_t test1 = tree_sum(dup_left(tree::node(
      UINT64_C(10), tree::node(UINT64_C(1), tree::leaf(), tree::leaf()),
      tree::node(UINT64_C(2), tree::leaf(), tree::leaf())),
                                                         true));
  /// test2: Deeper tree to stress memory.
  /// `dup_left (node 5 (node 3 (node 4 leaf leaf) leaf) leaf) true`
  /// Expected: `node 5 (node 3 (node 4 leaf leaf) leaf) (node 3 (node 4 leaf
  /// leaf) leaf)`
  /// tree_sum = 5 + (3 + 4 + 0) + (3 + 4 + 0) = 19
  /// BUG: right subtree is null -\> crash.
  static inline const uint64_t test2 = tree_sum(dup_left(tree::node(
      UINT64_C(5), tree::node(UINT64_C(3), tree::node(UINT64_C(4), tree::leaf(),
                                                      tree::leaf()),
                              tree::leaf()),
      tree::leaf()),
                                                         true));
  /// test3: Non-reuse path (use_count \> 1).
  /// This should work correctly because the normal branch uses
  /// `with_shifted_move_tracking` which properly shifts the indices.
  static inline const uint64_t test3 = []() {
    tree t = tree::node(UINT64_C(7),
                        tree::node(UINT64_C(8), tree::leaf(), tree::leaf()),
                        tree::node(UINT64_C(9), tree::leaf(), tree::leaf()));
    return tree_sum(dup_left(t, true)) + tree_sum(t);
  }();
};
