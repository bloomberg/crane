#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <type_traits>
#include <utility>
#include <variant>

struct Nat {
  static bool even(uint64_t n);
};

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

struct CPS {
  static uint64_t fact_cps(uint64_t n, const crane::fn<uint64_t(uint64_t)> &k);
  static uint64_t factorial(uint64_t n);
  static uint64_t fib_cps(uint64_t n, const crane::fn<uint64_t(uint64_t)> &k);
  static uint64_t fibonacci(uint64_t n);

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
  static P tree_rect(F &&leaf, G &&node, const tree &t) {
    if (std::holds_alternative<tree::Leaf>(t.v())) {
      const auto &[n] = std::get<tree::Leaf>(t.v());
      return leaf(n);
    } else {
      const auto &[t0, t1] = std::get<tree::Node>(t.v());
      return node(*t0, tree_rect<P>(leaf, node, *t0), *t1,
                  tree_rect<P>(leaf, node, *t1));
    }
  }

  template <typename P, typename F, typename G>
  static P tree_rec(F &&leaf, G &&node, const tree &t) {
    return tree_rect<P>(leaf, node, t);
  }

  static uint64_t tree_sum_cps(const tree &t,
                               const crane::fn<uint64_t(uint64_t)> &k);
  static uint64_t tree_sum(const tree &t);
  static uint64_t sum_cps(const List<uint64_t> &l,
                          const crane::fn<uint64_t(uint64_t)> &k);
  static uint64_t list_sum(const List<uint64_t> &l);
  static uint64_t
  partition_cps(const crane::fn<bool(uint64_t)> &p, const List<uint64_t> &l,
                const crane::fn<uint64_t(List<uint64_t>, List<uint64_t>)> &k);
  static uint64_t count_evens(const List<uint64_t> &l);
  static inline const uint64_t test_fact_5 = factorial(5);
  static inline const uint64_t test_fib_7 = fibonacci(7);
  static inline const uint64_t test_tree = tree_sum(
      tree::node(tree::node(tree::leaf(1), tree::leaf(2)), tree::leaf(3)));
  static inline const uint64_t test_list_sum =
      list_sum(List<uint64_t>::of({10, 20, 30}));
  static inline const uint64_t test_evens =
      count_evens(List<uint64_t>::of({1, 2, 3, 4, 5, 6}));
};
