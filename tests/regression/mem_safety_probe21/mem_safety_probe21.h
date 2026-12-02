#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct MemSafetyProbe21 {
  /// Probe 21: Loopified recursion with constructed-value arguments.
  ///
  /// Attack vectors:
  /// 1. Recursive calls where the tree argument is a CONSTRUCTOR CALL (not the
  /// same parameter). The loopifier stores raw pointers to tree parameters. If
  /// the recursive call creates a temporary tree, the pointer to the temporary
  /// may dangle after the temporary dies.
  /// 2. Non-tail recursive calls where both the original parameter AND a
  /// constructed tree are used, requiring frame saves and moves.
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
  /// TEST 1: Tail-recursive function where the recursive call takes a
  /// constructed tree. The loopifier must store the new tree somewhere that
  /// outlives the iteration.
  static uint64_t grow_and_sum(const tree &t, uint64_t n);
  static inline const uint64_t test_grow_and_sum =
      grow_and_sum(tree::leaf(), 3);
  /// TEST 2: Non-tail recursive with constructed tree argument. The recursive
  /// call creates a new tree AND uses the original.
  static uint64_t double_grow(const tree &t, uint64_t n);
  static inline const uint64_t test_double_grow =
      double_grow(tree::node(tree::leaf(), UINT64_C(5), tree::leaf()), 2);
  /// TEST 3: Two recursive calls, one with original tree, one with constructed
  /// tree.
  static uint64_t branch_grow(const tree &t, uint64_t n);
  static inline const uint64_t test_branch_grow =
      branch_grow(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()), 2);
  /// TEST 4: Recursive call where the tree argument is built from MULTIPLE
  /// constructor calls with the original tree embedded.
  static uint64_t embed_grow(const tree &t, uint64_t n);
  static inline const uint64_t test_embed_grow = embed_grow(tree::leaf(), 2);
  /// TEST 5: Accumulator pattern with tree building.
  static tree accum_tree(tree acc, uint64_t n);
  static inline const uint64_t test_accum_tree =
      tree_sum(accum_tree(tree::leaf(), 4));
  /// TEST 6: CPS-like pattern where the continuation builds a tree.
  static uint64_t cps_sum(const tree &t,
                          const crane::fn<uint64_t(uint64_t)> &k);
  static inline const uint64_t test_cps_sum =
      cps_sum(tree::node(tree::node(tree::leaf(), UINT64_C(1), tree::leaf()),
                         UINT64_C(2),
                         tree::node(tree::leaf(), UINT64_C(3), tree::leaf())),
              [](uint64_t n) { return n; });
  /// TEST 7: Mutually-referencing recursive call with tree construction at each
  /// level.
  static uint64_t weave(const tree &t1, const tree &t2, uint64_t n);
  static inline const uint64_t test_weave =
      weave(tree::node(tree::leaf(), UINT64_C(1), tree::leaf()),
            tree::node(tree::leaf(), UINT64_C(2), tree::leaf()), 2);
  /// TEST 8: Deep nesting with tree_sum at each level before recursion.
  static uint64_t sum_and_grow(const tree &t, uint64_t n);
  static inline const uint64_t test_sum_and_grow =
      sum_and_grow(tree::node(tree::leaf(), UINT64_C(1), tree::leaf()), 3);
};
