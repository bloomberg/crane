#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct MemSafetyProbe23 {
  /// Probe 23: Owned-parameter loopification with child recursion.
  ///
  /// Attack vector: Make the tree parameter OWNED (by value) by having the
  /// function return or store the original tree, while ALSO recursing on the
  /// tree's children. If the loopifier stores the tree by value in Enter frames
  /// AND stores raw pointers to children in After frames (because children flow
  /// to pointer-safe positions), the raw pointers dangle when the Enter frame's
  /// tree goes out of scope.
  ///
  /// Secondary: test interactions between loop variable reuse, clone
  /// correctness, and move semantics for complex value types.
  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree> a0;
      uint64_t a1;
      std::shared_ptr<tree> a2;
    };

    using variant_t = std::variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(_v) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree leaf() { return tree(Leaf{}); }

    static tree node(crane::shared_child_slot<tree> a0, uint64_t a1,
                     crane::shared_child_slot<tree> a2) {
      return tree(Node{a0.take(), a1, a2.take()});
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
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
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

    tree(const tree &) = default;
    tree &operator=(const tree &) = default;
    tree(tree &&) = default;
    tree &operator=(tree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F1>
  static P tree_rect(P f, F1 &&f0, const tree &t) {
    // Explicit stack for the non-tail recursion of tree_rect.
    struct _call {
      const tree *t;
    };

    struct _after_first_tree_rect {
      std::shared_ptr<tree> t0;
      uint64_t n;
      const tree *t1;
    };

    struct _after_second_tree_rect {
      std::shared_ptr<tree> t0;
      uint64_t n;
      const tree *t1;
      P tree_rect_result;
    };

    using _frame =
        std::variant<_call, _after_first_tree_rect, _after_second_tree_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&t});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [t_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree &t = *t_ptr;
        if (std::holds_alternative<tree::Leaf>(t.v())) {
          _result = f;
        } else {
          const auto &[t0, n, t1] = std::get<tree::Node>(t.v());
          _stack.emplace_back(_after_first_tree_rect{t0, n, t1.get()});
          _stack.emplace_back(_call{t0.get()});
        }
      } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
        auto [t0, n, t1_ptr] =
            std::move(std::get<_after_first_tree_rect>(_popped));
        _stack.pop_back();
        const tree &t1 = *t1_ptr;
        _stack.emplace_back(
            _after_second_tree_rect{std::move(t0), n, &t1, std::move(_result)});
        _stack.emplace_back(_call{&t1});
      } else {
        auto [t0, n, t1_ptr, tree_rect_result] =
            std::move(std::get<_after_second_tree_rect>(_popped));
        _stack.pop_back();
        const tree &t1 = *t1_ptr;
        _result =
            f0(*t0, std::move(tree_rect_result), n, t1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F1>
  static P tree_rec(P f, F1 &&f0, const tree &t) {
    return tree_rect<P>(std::move(f), f0, t);
  }

  static uint64_t tree_sum(const tree &t);
  static uint64_t tree_size(const tree &t);
  /// TEST 1: Return the ORIGINAL tree alongside recursive child processing. t
  /// escapes because it is returned. Recursive calls on l and r (children).
  /// Loopifier must handle: owned param + pointer-safe children.
  static std::pair<tree, uint64_t> sum_with_original(const tree &t);
  static inline const uint64_t test_sum_with_original = []() {
    std::pair<tree, uint64_t> r = sum_with_original(tree::node(
        tree::node(tree::leaf(), UINT64_C(3), tree::leaf()), UINT64_C(7),
        tree::node(tree::leaf(), UINT64_C(11), tree::leaf())));
    return r.second + tree_sum(std::move(r.first));
  }();
  /// TEST 2: Return a PAIR of the original tree and a transformed copy. Forces
  /// tree to be owned; two recursive calls on children.
  static std::pair<tree, tree> dup_and_double(const tree &t);
  static inline const uint64_t test_dup_and_double = []() {
    std::pair<tree, tree> r = dup_and_double(tree::node(
        tree::node(tree::leaf(), UINT64_C(3), tree::leaf()), UINT64_C(5),
        tree::node(tree::leaf(), UINT64_C(7), tree::leaf())));
    return tree_sum(std::move(r.first)) + tree_sum(std::move(r.second));
  }();
  /// TEST 3: Store children in result alongside recursive processing. l and r
  /// are extracted from match, BOTH used in result AND in recursive calls.
  /// Tests whether children are correctly cloned when they appear in both
  /// continuation and recursive positions.
  static std::pair<std::pair<tree, tree>, uint64_t>
  collect_children(const tree &t);
  static inline const uint64_t test_collect_children = []() {
    auto [p, s] = collect_children(tree::node(
        tree::node(tree::leaf(), UINT64_C(2), tree::leaf()), UINT64_C(5),
        tree::node(tree::leaf(), UINT64_C(8), tree::leaf())));
    auto [left_child, right_child] = std::move(p);
    return tree_sum(left_child) + tree_sum(right_child) + s;
  }();
  /// TEST 4: Recursive function that rebuilds tree with an ACCUMULATOR that
  /// captures the original tree. The accumulator forces the tree to be owned.
  /// Two recursive calls on children.
  static std::pair<tree, uint64_t> sum_with_acc(const tree &t, uint64_t acc);
  static inline const uint64_t test_sum_with_acc = []() {
    std::pair<tree, uint64_t> r = sum_with_acc(
        tree::node(tree::node(tree::leaf(), UINT64_C(1), tree::leaf()),
                   UINT64_C(2),
                   tree::node(tree::leaf(), UINT64_C(3), tree::leaf())),
        0);
    return r.second + tree_sum(std::move(r.first));
  }();
  /// TEST 5: Function using tree_sum on children INSIDE the same expression as
  /// recursive calls. Tests that child pointers remain valid when other
  /// operations happen on the same tree.
  static std::pair<uint64_t, uint64_t> interleaved_ops(const tree &t);
  static inline const uint64_t test_interleaved_ops = []() {
    std::pair<uint64_t, uint64_t> r = interleaved_ops(tree::node(
        tree::node(tree::leaf(), UINT64_C(2), tree::leaf()), UINT64_C(5),
        tree::node(tree::leaf(), UINT64_C(3), tree::leaf())));
    return r.first + r.second;
  }();
  /// TEST 6: Nested tree type — tree of trees. Tests clone correctness for
  /// deeply nested value types.
  static uint64_t flatten_tree_of_trees(const tree &t, const tree &inner);
  static inline const uint64_t test_flatten_tree_of_trees =
      flatten_tree_of_trees(
          tree::node(tree::node(tree::leaf(), UINT64_C(1), tree::leaf()),
                     UINT64_C(2),
                     tree::node(tree::leaf(), UINT64_C(3), tree::leaf())),
          tree::node(tree::leaf(), UINT64_C(10), tree::leaf()));
  /// TEST 7: Two recursive calls where one takes a CONSTRUCTED tree with t
  /// embedded AND another takes a child of t. Forces t to NOT be pointer-safe.
  /// The After frame saves state for the child-based call.
  static uint64_t mixed_recurse(const tree &t, uint64_t n);
  static inline const uint64_t test_mixed_recurse =
      mixed_recurse(tree::node(tree::leaf(), UINT64_C(5), tree::leaf()), 1);
  /// TEST 8: Three-way split: function returns original tree AND uses tree_size
  /// on children. Forces tree owned; exercises the interplay between clone,
  /// move, and raw pointer in continuation frames.
  static std::pair<tree, uint64_t> annotate_sizes(const tree &t);
  static inline const uint64_t test_annotate_sizes = []() {
    std::pair<tree, uint64_t> r = annotate_sizes(tree::node(
        tree::node(tree::leaf(), UINT64_C(10), tree::leaf()), UINT64_C(20),
        tree::node(tree::leaf(), UINT64_C(30), tree::leaf())));
    return tree_sum(std::move(r.first)) + r.second;
  }();
};
