#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const A &>
  List<T1> map(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<T1>::nil();
        (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l0] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<T1>::Cons(f(a), nullptr);
        List<T1> &_node =
            _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
        cur = l0.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct MapPartialApp {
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
    if (std::holds_alternative<tree::Leaf>(t.v())) {
      return f;
    } else {
      const auto &[t0, n, t1] = std::get<tree::Node>(t.v());
      return f0(*t0, tree_rect<P>(f, f0, *t0), n, *t1,
                tree_rect<P>(f, f0, *t1));
    }
  }

  template <typename P, typename F1>
  static P tree_rec(P f, F1 &&f0, const tree &t) {
    return tree_rect<P>(std::move(f), f0, t);
  }

  static uint64_t tree_sum(const tree &t);
  /// wrap: takes tree and nat, builds Node with leaves.
  static tree wrap(const tree &t, uint64_t v);
  /// Sum a list of nats.
  static uint64_t sum_list(const List<uint64_t> &l);
  /// BUG HYPOTHESIS: Create a partial application (wrap t), store it, then
  /// apply it to multiple values from a list via map. The same closure is
  /// invoked repeatedly through list traversal. If std::move(t) is inside the
  /// lambda, first invocation moves t, subsequent ones get null.
  ///
  /// Expected: t = Node Leaf 10 Leaf (sum = 10) f = wrap t map (fun v =\>
  /// tree_sum (f v)) `1; 2; 3` =
  /// `tree_sum(Node(t,1,Leaf)); tree_sum(Node(t,2,Leaf)); tree_sum(Node(t,3,Leaf))`
  /// = `10+1; 10+2; 10+3` = `11; 12; 13` sum_list `11; 12; 13` = 36
  static inline const uint64_t map_partial_bug = []() {
    return []() {
      tree t = tree::node(tree::leaf(), UINT64_C(10), tree::leaf());
      crane::fn<tree(uint64_t)> f =
          [=, t = std::move(t)](uint64_t _x0) -> tree { return wrap(t, _x0); };
      List<uint64_t> results =
          List<uint64_t>::cons(
              UINT64_C(1),
              List<uint64_t>::cons(
                  UINT64_C(2),
                  List<uint64_t>::cons(UINT64_C(3),
                                       List<uint64_t>::nil())))
              .template map<uint64_t>(
              [=, f = std::move(f)](uint64_t v) { return tree_sum(f(v)); });
      return sum_list(results);
    }();
  }();
  /// Variation: store the partial app in a pair, extract it, then map. Extra
  /// indirection through pair.
  static inline const uint64_t map_partial_pair = []() {
    return []() {
      tree t = tree::node(tree::leaf(), UINT64_C(10), tree::leaf());
      crane::fn<tree(uint64_t)> f =
          [=, t = std::move(t)](uint64_t _x0) -> tree { return wrap(t, _x0); };
      std::pair<crane::fn<tree(uint64_t)>, uint64_t> p =
          std::make_pair(std::move(f), UINT64_C(0));
      List<uint64_t> results =
          List<uint64_t>::cons(
              UINT64_C(1),
              List<uint64_t>::cons(
                  UINT64_C(2),
                  List<uint64_t>::cons(UINT64_C(3),
                                       List<uint64_t>::nil())))
              .template map<uint64_t>([=, p = std::move(p)](uint64_t v) {
            return tree_sum(p.first(v));
          });
      return sum_list(results);
    }();
  }();
  /// Variation: two closures mapped over same list.
  static inline const uint64_t map_two_closures = []() {
    return []() {
      tree t1 = tree::node(tree::leaf(), UINT64_C(10), tree::leaf());
      tree t2 = tree::node(tree::leaf(), UINT64_C(20), tree::leaf());
      crane::fn<tree(uint64_t)> f1 =
          [=, t1 = std::move(t1)](uint64_t _x0) -> tree {
            return wrap(t1, _x0);
          };
      crane::fn<tree(uint64_t)> f2 =
          [=, t2 = std::move(t2)](uint64_t _x0) -> tree {
            return wrap(t2, _x0);
          };
      List<uint64_t> r1 =
          List<uint64_t>::cons(
              UINT64_C(1),
              List<uint64_t>::cons(UINT64_C(2),
                                   List<uint64_t>::nil()))
              .template map<uint64_t>(
              [=, f1 = std::move(f1)](uint64_t v) { return tree_sum(f1(v)); });
      List<uint64_t> r2 =
          List<uint64_t>::cons(
              UINT64_C(3),
              List<uint64_t>::cons(UINT64_C(4),
                                   List<uint64_t>::nil()))
              .template map<uint64_t>(
              [=, f2 = std::move(f2)](uint64_t v) { return tree_sum(f2(v)); });
      return sum_list(r1) + sum_list(r2);
    }();
  }();
};
