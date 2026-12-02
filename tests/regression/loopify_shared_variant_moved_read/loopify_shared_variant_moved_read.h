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
#include <cstddef>
#include <cstdint>
#include <type_traits>
#include <utility>

/// Polymorphic lists and some operations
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

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (crane::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = crane::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }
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

  template <typename P, typename F1>
  static P tree_rect(P f, F1 &&f0, const tree &t) {
    // Explicit stack for the non-tail recursion of tree_rect.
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
        auto [t_ptr] = std::move(crane::get<_call>(_popped));
        _stack.pop_back();
        const tree &t = *t_ptr;
        if (crane::holds_alternative<tree::Leaf>(t.v())) {
          _result = f;
        } else {
          const auto &[l, v, r] = crane::get<tree::Node>(t.v());
          _stack.emplace_back(_after_first_tree_rect{l, v, r.get()});
          _stack.emplace_back(_call{l.get()});
        }
      } else if (crane::holds_alternative<_after_first_tree_rect>(_popped)) {
        auto [l, v, r_ptr] =
            std::move(crane::get<_after_first_tree_rect>(_popped));
        _stack.pop_back();
        const tree &r = *r_ptr;
        _stack.emplace_back(
            _after_second_tree_rect{std::move(l), v, &r, std::move(_result)});
        _stack.emplace_back(_call{&r});
      } else {
        auto [l, v, r_ptr, tree_rect_result] =
            std::move(crane::get<_after_second_tree_rect>(_popped));
        _stack.pop_back();
        const tree &r = *r_ptr;
        _result = f0(*l, std::move(tree_rect_result), v, r, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F1>
  static P tree_rec(P f, F1 &&f0, const tree &t) {
    return tree_rect<P>(std::move(f), f0, t);
  }

  static tree g(const List<uint64_t> &l);
  static uint64_t size(const tree &t);
  static inline const uint64_t result = size(g(List<uint64_t>::cons(
      UINT64_C(1),
      List<uint64_t>::cons(
          UINT64_C(2),
          List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil())))));
};
