#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

/// A tail loop moves a parameter into its own next value only where that value
/// reads it for the last time in the turn (Ownership_ir.continue_moves).
struct LoopifyAccumulatorReadElsewhere {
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

  template <typename P, typename F>
  static P tree_rect(P leaf0, F &&node0, const tree &t) {
    // _stack holds the calls still to run and the work left after each.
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
        const tree &t = *std::get<_call>(_popped).t;
        _stack.pop_back();
        if (std::holds_alternative<tree::Leaf>(t.v())) {
          _result = leaf0;
        } else {
          const auto &[t0, n, t1] = std::get<tree::Node>(t.v());
          _stack.emplace_back(_after_first_tree_rect{t0, n, t1.get()});
          _stack.emplace_back(_call{t0.get()});
        }
      } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
        const tree &t1 = *std::get<_after_first_tree_rect>(_popped).t1;
        auto [t0, n, _] = std::move(std::get<_after_first_tree_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_tree_rect{std::move(t0), n, &t1, std::move(_result)});
        _stack.emplace_back(_call{&t1});
      } else {
        const tree &t1 = *std::get<_after_second_tree_rect>(_popped).t1;
        auto [t0, n, _, tree_rect_result] =
            std::move(std::get<_after_second_tree_rect>(_popped));
        _stack.pop_back();
        _result =
            node0(*t0, std::move(tree_rect_result), n, t1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F>
  static P tree_rec(P leaf0, F &&node0, const tree &t) {
    return tree_rect<P>(std::move(leaf0), node0, t);
  }

  static uint64_t size(const tree &t);
  static uint64_t keys(const tree &t);
  /// Rebuilt around itself in a turn under a match on a nat, which is spelled
  /// as an `if`: the one read is the turn's last, and is moved.
  static tree grow(uint64_t n, tree acc);
  /// Read twice by its own next value and once more by the count's: no read is
  /// the turn's last, and none is moved.
  static std::pair<uint64_t, tree> grow_counted(uint64_t n, const tree &acc,
                                                uint64_t count);
  /// Rebuilt around itself in a turn under a match on another parameter, whose
  /// parts the same next value reads.
  static tree graft(const tree &t, tree acc);
  static inline const uint64_t test_grow_size = size(grow(3, tree::leaf()));
  static inline const std::pair<uint64_t, tree> test_counted =
      grow_counted(3, tree::leaf(), 0);
  static inline const uint64_t test_counted_count = test_counted.first;
  static inline const uint64_t test_counted_size = size(test_counted.second);
  static inline const tree test_graft = tree::node(
      tree::node(tree::leaf(), 2, tree::node(tree::leaf(), 1, tree::leaf())), 3,
      tree::leaf());
  static inline const uint64_t test_graft_size = size(test_graft);
  static inline const uint64_t test_graft_keys = keys(test_graft);
};
