#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

/// `bool_` is the datatype of the boolean values `true` and `false`.
enum class Bool_ { TRUE_, FALSE_ };

/// `nat` is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in `nat` can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`.
struct Nat {
  // TYPES
  struct O {};

  struct S {
    std::shared_ptr<Nat> a0;
  };

  using variant_t = std::variant<O, S>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Nat() {}

  explicit Nat(O _v) : v_(_v) {}

  explicit Nat(S _v) : v_(std::move(_v)) {}

  static Nat o() { return Nat(O{}); }

  static Nat s(crane::shared_child_slot<Nat> a0) { return Nat(S{a0.take()}); }

  // MANIPULATORS
  ~Nat() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat> {
      if (auto *_alt = std::get_if<S>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Nat> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Nat(const Nat &) = default;
  Nat &operator=(const Nat &) = default;
  Nat(Nat &&) = default;
  Nat &operator=(Nat &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  Nat max(const Nat &m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (true) {
      if (std::holds_alternative<O>(cur->v())) {
        auto _value = *cur_m;
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      const auto &[n_] = std::get<S>(cur->v());
      if (std::holds_alternative<O>(cur_m->v())) {
        auto _value = *cur;
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      const auto &[m_] = std::get<S>(cur_m->v());
      auto _cell = S(nullptr);
      Nat &_node = _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                          : _root.emplace(std::move(_cell));
      _write = &std::get<S>(_node.v_mut()).a0;
      cur = n_.get();
      cur_m = m_.get();
    }
    return std::move(*_root);
  }

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *cur = this;
    while (const auto *s = std::get_if<S>(&cur->v())) {
      const auto &[p] = *s;
      auto _cell = S(nullptr);
      Nat &_node = _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                          : _root.emplace(std::move(_cell));
      _write = &std::get<S>(_node.v_mut()).a0;
      cur = p.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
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

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

template <typename A> struct Tree {
  // TYPES
  struct Leaf {};

  struct Node {
    std::shared_ptr<Tree<A>> t1;
    A x;
    std::shared_ptr<Tree<A>> t2;
  };

  using variant_t = std::variant<Leaf, Node>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Tree() {}

  explicit Tree(Leaf _v) : v_(_v) {}

  explicit Tree(Node _v) : v_(std::move(_v)) {}

  static Tree<A> leaf() { return Tree<A>(Leaf{}); }

  static Tree<A> node(crane::shared_child_slot<Tree<A>> t1, A x,
                      crane::shared_child_slot<Tree<A>> t2) {
    return Tree<A>(Node{t1.take(), std::move(x), t2.take()});
  }

  // MANIPULATORS
  ~Tree() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    if (std::holds_alternative<Leaf>(v_mut())) {
      return;
    }
    if (auto *_alt = std::get_if<Node>(&v_mut())) {
      if (!((_alt->t1 && _alt->t1.use_count() == 1) ||
            (_alt->t2 && _alt->t2.use_count() == 1))) {
        return;
      }
    }
    crane::small_vector<std::shared_ptr<Tree<A>>> _stack = {};
    auto _drain = [&](variant_t &_v) {
      if (auto *_alt = std::get_if<Node>(&_v)) {
        if (_alt->t1 && _alt->t1.use_count() == 1) {
          _stack.push_back(std::move(_alt->t1));
        }
        if (_alt->t2 && _alt->t2.use_count() == 1) {
          _stack.push_back(std::move(_alt->t2));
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

  Tree(const Tree &) = default;
  Tree &operator=(const Tree &) = default;
  Tree(Tree &&) = default;
  Tree &operator=(Tree &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  template <typename T1, typename F> T1 tree_rect(T1 leaf0, F &&node0) const {
    if (std::holds_alternative<typename Tree<A>::Leaf>(this->v())) {
      return leaf0;
    }
    const auto &[t0, a, t1] = std::get<typename Tree<A>::Node>(this->v());
    return node0(*t0, t0->template tree_rect<T1>(leaf0, node0), a, *t1,
                 t1->template tree_rect<T1>(leaf0, node0));
  }

  template <typename T1, typename F> T1 tree_rec(T1 leaf0, F &&node0) const {
    return this->template tree_rect<T1>(std::move(leaf0), node0);
  }

  /// Returns `true` if `t` is a `leaf`, `false` otherwise.
  Bool_ is_leaf() const {
    if (std::holds_alternative<typename Tree<A>::Leaf>(this->v())) {
      return Bool_::TRUE_;
    }
    return Bool_::FALSE_;
  }

  /// Number of nodes in tree `t`. A `leaf` counts as 1.
  Nat size() const {
    if (std::holds_alternative<typename Tree<A>::Leaf>(this->v())) {
      return Nat::s(Nat::o());
    }
    const auto &[l, _, r] = std::get<typename Tree<A>::Node>(this->v());
    return Nat::s(l->size()).add(r->size());
  }

  /// Height of tree `t`. A `leaf` has height 1.
  Nat height() const {
    if (std::holds_alternative<typename Tree<A>::Leaf>(this->v())) {
      return Nat::s(Nat::o());
    }
    const auto &[l, _, r] = std::get<typename Tree<A>::Node>(this->v());
    return Nat::s(l->height().max(r->height()));
  }

  /// Collect all values in `t` into a list via in-order traversal.
  List<A> flatten() const {
    if (std::holds_alternative<typename Tree<A>::Leaf>(this->v())) {
      return List<A>::nil();
    }
    const auto &[l, x, r] = std::get<typename Tree<A>::Node>(this->v());
    return l->flatten().app(List<A>::cons(x, r->flatten()));
  }

  /// Mirror image of `t`: swap the left and right subtree at every node.
  Tree<A> mirror() const {
    if (std::holds_alternative<typename Tree<A>::Leaf>(this->v())) {
      return Tree<A>::leaf();
    }
    const auto &[l, x, r] = std::get<typename Tree<A>::Node>(this->v());
    return Tree<A>::node(r->mirror(), x, l->mirror());
  }

  /// Merge two trees `t1` and @p t2 element-wise using @p combine. Subtrees
  /// beyond the shape of the other tree are truncated.
  ///
  /// @tparam F callable for parameter @p combine
  template <typename F>
    requires std::is_invocable_r_v<A, F &, const A &, const A &>
  Tree<A> merge(F &&combine, const Tree<A> &t2) const {
    if (std::holds_alternative<typename Tree<A>::Leaf>(this->v())) {
      if (std::holds_alternative<typename Tree<A>::Leaf>(t2.v())) {
        return Tree<A>::leaf();
      } else {
        const auto &[_, a, _] = std::get<typename Tree<A>::Node>(t2.v());
        return Tree<A>::node(Tree<A>::leaf(), a, Tree<A>::leaf());
      }
    } else {
      const auto &[l1, a1, r1] = std::get<typename Tree<A>::Node>(this->v());
      if (std::holds_alternative<typename Tree<A>::Leaf>(t2.v())) {
        return Tree<A>::node(Tree<A>::leaf(), a1, Tree<A>::leaf());
      } else {
        const auto &[l2, a2, r2] = std::get<typename Tree<A>::Node>(t2.v());
        return Tree<A>::node(l1->merge(combine, *l2), combine(a1, a2),
                             r1->merge(combine, *r2));
      }
    }
  }

  /// Keep the original root when no edit is requested. On the other path the
  /// order of the two same-typed children matters.
  Tree<Bool_> edit_root(Bool_ keep) const {
    if (std::holds_alternative<typename Tree<Bool_>::Leaf>(this->v())) {
      return Tree<Bool_>::leaf();
    }
    const auto &[l, x, r] = std::get<typename Tree<Bool_>::Node>(this->v());
    switch (keep) {
    case Bool_::TRUE_: {
      return *this;
    }
    case Bool_::FALSE_: {
      return Tree<Bool_>::node(crane::shared_child(r), x,
                               crane::shared_child(l));
    }
    default:
      std::unreachable();
    }
  }

  static const Tree<Nat> &tree1() {
    static const Tree<Nat> v =
        Tree<Nat>::node(
            Tree<Nat>::node(Tree<Nat>::leaf(), Nat::s(Nat::s(Nat::s(Nat::o()))),
                            Tree<Nat>::node(Tree<Nat>::leaf(),
                                            Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(
                                                Nat::s(Nat::s(Nat::o()))))))),
                                            Tree<Nat>::leaf())),
            Nat::s(Nat::o()), Tree<Nat>::node(
                                  Tree<Nat>::leaf(),
                                  Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))),
                                  Tree<Nat>::node(
                                      Tree<Nat>::node(
                                          Tree<Nat>::leaf(),
                                          Nat::s(
                                              Nat::s(Nat::s(Nat::s(
                                                  Nat::s(Nat::s(Nat::o())))))),
                                          Tree<Nat>::leaf()),
                                      Nat::s(Nat::s(Nat::o())),
                                      Tree<Nat>::leaf())));
    return v;
  }
};
