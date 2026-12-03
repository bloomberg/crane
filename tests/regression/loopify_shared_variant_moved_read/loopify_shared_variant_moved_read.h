#pragma once
/// @file
/// Found by Ephyra round 24 (under `CRANE_LOOPIFY_CENSUS`, which turns Loopify
/// on everywhere; `Set Crane Loopify` is enough). Under Loopify and
/// SharedVariant, a recursion over a list whose `cons` case folds a one-element
/// list with a step that matches on the tail `r`, starting from a `match` on
/// `r` whose `cons` branch is the recursive call `g r`. The ownership check
/// under `CRANE_CHECK_IR` reported "k is read after it is moved": the frame
/// loop's base case passed `std::move(k)`, `k` being the `static const` the
/// constant `Node Leaf 1 Leaf` is hoisted to. Fixed: Normalize's temporary for
/// the fold's initial value was moved at its use, and putting the temporary
/// back (`Cpp_passes.Temporaries`) kept the move on any local it held, the
/// hoisted static included. A static local is read again by every later
/// evaluation, so the move is dropped there.
///
/// Expected: extracts under `CRANE_CHECK_IR`; `size (g [1; 2; 3]) = 1`.

#include "crane_variant.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <cstdint>
#include <initializer_list>
#include <ranges>
#include <utility>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    crane::shared_box<List<A>> l;
  };

  using variant_t = crane::shared_variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, List<A> l) {
    return List<A>(
        Cons{std::move(a), crane::shared_box<List<A>>::make(std::move(l))});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct LoopifySharedVariantMovedRead {
  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      crane::shared_box<tree> l;
      uint64_t v_1;
      crane::shared_box<tree> r;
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

    static tree node(tree l, uint64_t v_1, tree r) {
      return tree(Node{crane::shared_box<tree>::make(std::move(l)), v_1,
                       crane::shared_box<tree>::make(std::move(r))});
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
      crane::shared_box<tree> l;
      uint64_t v;
      const tree *r;
    };

    struct _after_second_tree_rect {
      crane::shared_box<tree> l;
      uint64_t v;
      const tree *r;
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
          const auto &[l, v, r] = crane::get<tree::Node>(t.v());
          _stack.emplace_back(_after_first_tree_rect{l, v, r.get()});
          _stack.emplace_back(_call{l.get()});
        }
      } else if (crane::holds_alternative<_after_first_tree_rect>(_popped)) {
        const tree &r = *crane::get<_after_first_tree_rect>(_popped).r;
        auto [l, v, _] = std::move(crane::get<_after_first_tree_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_tree_rect{std::move(l), v, &r, std::move(_result)});
        _stack.emplace_back(_call{&r});
      } else {
        const tree &r = *crane::get<_after_second_tree_rect>(_popped).r;
        auto [l, v, _, tree_rect_result] =
            std::move(crane::get<_after_second_tree_rect>(_popped));
        _stack.pop_back();
        _result =
            node(*l, std::move(tree_rect_result), v, r, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F>
  static P tree_rec(P leaf, F &&node, const tree &t) {
    return tree_rect<P>(std::move(leaf), node, t);
  }

  static tree g(const List<uint64_t> &l);
  static uint64_t size(const tree &t);
  static inline const uint64_t result = size(g(List<uint64_t>::of({1, 2, 3})));
};
