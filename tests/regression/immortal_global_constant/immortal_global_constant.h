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

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = crane::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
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
  static inline const entry entry_table = crane::immortal(entry{7, full(3)});
  static List<uint64_t> upto(uint64_t n, List<uint64_t> acc);
  static inline const List<uint64_t> long_table =
      crane::immortal(upto(100000, List<uint64_t>::nil()));
  /// Built at run time: counted.
  static tree fresh(uint64_t d);
  /// A copy of the global per call.
  static uint64_t sizes(uint64_t n);
};
