#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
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

  template <typename U>
  explicit List(crane::source_node<List<U>> _node)
      : v_([&](const List<U> &_other) -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  List(const List<U> &_other) : List(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](List<A> &_to, const List<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename List<U>::Cons>(&_from.v())) {
            if (_src->l) {
              std::get<Cons>(_to.v_mut())
                  .l = std::make_shared<List<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Cons>(_to.v_mut()).l, _src->l);
            }
          }
        });
  }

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
/// A local fixpoint returning a function through a non-tail recursive call
/// (<tt>let rv := go r acc in if \.\. then (fun _ =\> Leaf) else rv</tt>), in a
/// match branch, called on a literal []: under CRANE_CHECK_IR=1 "closure
/// escape: the local fixpoint go escapes in its generated code but nowhere in
/// Core". The tail-call shapes in local_fix_returns_function and
/// local_fix_function_result_inlined are fixed. Eta-expanded to the function's
/// argument, `go r acc` is a partial application, whose closure holds `go`:
/// escape analysis now counts one as an escape.
struct LocalFixNontailFunctionResult {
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
    const auto &[t1, n, t3] = std::get<tree::Node>(t0.v());
    return node(*t1, tree_rect<P>(leaf, node, *t1), n, *t3,
                tree_rect<P>(leaf, node, *t3));
  }

  template <typename P, typename F>
  static P tree_rec(P leaf, F &&node, const tree &t0) {
    return tree_rect<P>(std::move(leaf), node, t0);
  }

  template <typename F> static tree g(const tree &t0, F &&x) {
    if (std::holds_alternative<tree::Leaf>(t0.v())) {
      auto go_impl = [](auto &_self_go, List<tree> l,
                        crane::fn<tree(crane::fn<uint64_t(uint64_t)>)> acc,
                        crane::fn<uint64_t(uint64_t)> x0) -> tree {
        if (std::holds_alternative<List<tree>::Nil>(l.v())) {
          return tree::leaf();
        }
        const auto &[_, r] = std::get<List<tree>::Cons>(l.v());
        const List<tree> &r_value = *r;
        crane::fn<tree(crane::fn<uint64_t(uint64_t)>)> rv =
            [=, r_value = r_value, acc = std::move(acc)](
                crane::fn<uint64_t(uint64_t)> _pa0) {
              return _self_go(_self_go, r_value, std::move(acc), _pa0);
            };
        return false ? tree::leaf() : rv(std::move(x0));
      };
      List<tree> l0 = List<tree>::nil();
      crane::fn<tree(crane::fn<uint64_t(uint64_t)>)> acc0 =
          [](const crane::fn<uint64_t(uint64_t)> &) { return tree::leaf(); };
      crane::fn<uint64_t(uint64_t)> x1 = x;
      return go_impl(go_impl, std::move(l0), std::move(acc0), std::move(x1));
    }
    return tree::leaf();
  }

  static inline const bool t =
      (std::holds_alternative<tree::Leaf>(
           g(tree::leaf(), [](uint64_t x) { return x; }).v()) ? true : false);

  struct pt {
    uint64_t px;
    bool py;
  };

  /// Variants: the call in mutual fixpoints, through a second local fixpoint
  /// whose step returns its function accumulator, and with the outer fixpoint
  /// called inside the inner one's step.
  static List<pt> h6a(uint64_t n, const tree &x);
  static List<pt> h6b(uint64_t n, const tree &x);
  static List<pt> k1(uint64_t n, const tree &x);
  static inline const uint64_t t2 =
      h6a(3, tree::leaf()).length() + k1(2, tree::leaf()).length();
};
