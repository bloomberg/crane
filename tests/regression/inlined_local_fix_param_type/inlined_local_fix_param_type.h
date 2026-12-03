#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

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

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane: a generated program, shrunk by ephyra and reduced by hand.
///
/// A local fixpoint called once with a literal list of pairs, inside a
/// polymorphic definition, is inlined; its list parameter is declared
/// `List<T1>` although the literal is `List<std::pair<uint64_t, T1>>`. The
/// converting constructor compiles, and at run time throws
/// `std::logic_error: unreachable: inactive constructor field at this instantiation`
/// (wrong type, caught only by that guard).
struct InlinedLocalFixParamType {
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
  static P tree_rect(P leaf, F &&node, const tree &t0) {
    if (std::holds_alternative<tree::Leaf>(t0.v())) {
      return leaf;
    }
    const auto &[t1, n, t2] = std::get<tree::Node>(t0.v());
    return node(*t1, tree_rect<P>(leaf, node, *t1), n, *t2,
                tree_rect<P>(leaf, node, *t2));
  }

  template <typename P, typename F>
  static P tree_rec(P leaf, F &&node, const tree &t0) {
    return tree_rect<P>(std::move(leaf), node, t0);
  }

  template <typename A> static List<std::optional<tree>> f(const A &a) {
    const List<tree> &l0 = [&]() {
      List<std::pair<uint64_t, A>> l = List<std::pair<uint64_t, A>>::cons(
          std::make_pair(UINT64_C(0), a), List<std::pair<uint64_t, A>>::nil());
      List<tree> acc = List<tree>::nil();
      if (std::holds_alternative<typename List<std::pair<uint64_t, A>>::Nil>(
              l.v())) {
        return acc;
      }
      return List<tree>::nil();
    }();
    const List<std::optional<tree>> &_x = List<std::optional<tree>>::nil();
    const List<tree> *cur_l = &l0;
    while (const auto *c = std::get_if<List<tree>::Cons>(&cur_l->v())) {
      const auto &[_, r] = *c;
      cur_l = r.get();
    }
    return List<std::optional<tree>>::nil();
  }

  static inline const uint64_t t = f<uint64_t>(0).length();

  /// The same defect with the list literal's elements themselves lists: `go`'s
  /// parameter was declared `List<T1>` for a `List<List<T1>>`.
  template <typename A> static uint64_t g(const A &) {
    auto go_impl = [](auto &_self_go, const List<List<A>> &l) -> uint64_t {
      if (std::holds_alternative<typename List<List<A>>::Nil>(l.v())) {
        return 0;
      }
      const auto &[_, r] = std::get<typename List<List<A>>::Cons>(l.v());
      return _self_go(_self_go, *r) + 1;
    };
    const List<List<A>> &l0 = List<List<A>>::cons(
        List<A>::nil(),
        List<List<A>>::cons(List<A>::nil(), List<List<A>>::nil()));
    return go_impl(go_impl, l0);
  }

  static inline const uint64_t u = g<bool>(true);

  /// The same defect with a record accumulator, the list's elements pairs with
  /// the record, under a projection.
  struct pt {
    uint64_t px;
    bool py;
  };

  template <typename A> static bool h(const A &a) {
    return [&]() {
      auto go = [&](const List<std::pair<A, pt>> &l, pt acc) -> pt {
        pt cur_acc = std::move(acc);
        const List<std::pair<A, pt>> *cur_l = &l;
        while (
            const auto *c =
                std::get_if<typename List<std::pair<A, pt>>::Cons>(&cur_l->v())) {
          const auto &[_, r] = *c;
          cur_acc = pt{0, true};
          cur_l = r.get();
        }
        return cur_acc;
      };
      return go(List<std::pair<A, pt>>::cons(std::make_pair(a, pt{0, true}),
                                             List<std::pair<A, pt>>::nil()),
                pt{0, false});
    }().py;
  }

  static inline const bool v = h<uint64_t>(9);
};
