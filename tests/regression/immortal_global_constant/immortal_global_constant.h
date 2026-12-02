#pragma once
/// @file
/// `Set Crane SharedVariant`: a global is a constant, built once before `main`,
/// and every block it holds is immortal -- reached through a pair, a record or
/// a list as well -- so copying or dropping any part of it leaves its counts
/// alone. A value built at run time is counted as before. `long_table` is
/// longer than the walk that marks a constant recurses: past a bounded depth
/// the rest is queued, so marking it takes no more stack than a short one.

#include "crane_variant.h"
#include "shared_variant.h"
#include "small_vector.h"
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

struct ImmortalGlobalConstant {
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

  template <typename P, typename F1>
  static P tree_rect(P f, F1 &&f0, const tree &t) {
    // Explicit stack for the non-tail recursion of tree_rect.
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
        auto [t_ptr] = std::move(crane::get<_call>(_popped));
        _stack.pop_back();
        const tree &t = *t_ptr;
        if (crane::holds_alternative<tree::Leaf>(t.v())) {
          _result = f;
        } else {
          const auto &[t0, n, t1] = crane::get<tree::Node>(t.v());
          _stack.emplace_back(_after_first_tree_rect{t0, n, t1.get()});
          _stack.emplace_back(_call{t0.get()});
        }
      } else if (crane::holds_alternative<_after_first_tree_rect>(_popped)) {
        auto [t0, n, t1_ptr] =
            std::move(crane::get<_after_first_tree_rect>(_popped));
        _stack.pop_back();
        const tree &t1 = *t1_ptr;
        _stack.emplace_back(
            _after_second_tree_rect{std::move(t0), n, &t1, std::move(_result)});
        _stack.emplace_back(_call{&t1});
      } else {
        auto [t0, n, t1_ptr, tree_rect_result] =
            std::move(crane::get<_after_second_tree_rect>(_popped));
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

  static tree full(uint64_t d);
  static uint64_t size(const tree &t);

  struct entry {
    uint64_t key;
    tree value;
  };

  [[gnu::used]] static inline const tree table = crane::immortal(full(4));
  static inline const std::pair<tree, List<tree>> pair_table =
      crane::immortal(std::make_pair(
          full(2), List<tree>::cons(
                       full(1), List<tree>::cons(full(3), List<tree>::nil()))));
  static inline const entry entry_table =
      crane::immortal(entry{UINT64_C(7), full(3)});
  static List<uint64_t> upto(uint64_t n, List<uint64_t> acc);
  static inline const List<uint64_t> long_table =
      crane::immortal(upto(100000, List<uint64_t>::nil()));
  /// Built at run time: counted.
  static tree fresh(uint64_t d);
  /// A copy of the global per call.
  static uint64_t sizes(uint64_t n);
};
