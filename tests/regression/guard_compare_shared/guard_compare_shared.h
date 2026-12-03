#pragma once
/// @file
/// `Crane Guard Compare` on a loop-transformed structural comparison over a
/// shared variant: the guard answers `Eq` at once where both arguments are the
/// same value -- the same block -- and the comparison stops there rather than
/// going on through the rest of its body.

#include "crane_variant.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <cstdint>
#include <optional>
#include <utility>

enum class Comparison { EQ, LT, GT };

struct GuardCompareShared {
  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      crane::shared_box<tree> a0;
      uint64_t a1;
      crane::shared_box<tree> a2;
    };

    using variant_t = crane::shared_variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(_v) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree leaf() { return tree(Leaf{}); }

    static tree node(tree a0, uint64_t a1, tree a2) {
      return tree(Node{crane::shared_box<tree>::make(std::move(a0)), a1,
                       crane::shared_box<tree>::make(std::move(a2))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
  static P tree_rect(P leaf, F &&node, const tree &t) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const tree *t;
    };

    struct _after_first_tree_rect {
      crane::shared_box<tree> t0;
      uint64_t n;
      const tree *t1;
    };

    struct _after_second_tree_rect {
      crane::shared_box<tree> t0;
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
      if (crane::holds_alternative<_call>(_popped)) {
        const tree &t = *crane::get<_call>(_popped).t;
        _stack.pop_back();
        if (crane::holds_alternative<tree::Leaf>(t.v())) {
          _result = leaf;
        } else {
          const auto &[t0, n, t1] = crane::get<tree::Node>(t.v());
          _stack.emplace_back(_after_first_tree_rect{t0, n, t1.get()});
          _stack.emplace_back(_call{t0.get()});
        }
      } else if (crane::holds_alternative<_after_first_tree_rect>(_popped)) {
        const tree &t1 = *crane::get<_after_first_tree_rect>(_popped).t1;
        auto [t0, n, _] =
            std::move(crane::get<_after_first_tree_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_tree_rect{std::move(t0), n, &t1, std::move(_result)});
        _stack.emplace_back(_call{&t1});
      } else {
        const tree &t1 = *crane::get<_after_second_tree_rect>(_popped).t1;
        auto [t0, n, _, tree_rect_result] =
            std::move(crane::get<_after_second_tree_rect>(_popped));
        _stack.pop_back();
        _result =
            node(*t0, std::move(tree_rect_result), n, t1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F>
  static P tree_rec(P leaf, F &&node, const tree &t) {
    return tree_rect<P>(std::move(leaf), node, t);
  }

  static Comparison tcompare(const tree &a, const tree &b);
  static tree build(uint64_t n);
};
