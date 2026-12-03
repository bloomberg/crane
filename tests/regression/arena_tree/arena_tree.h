#pragma once
/// @file

#include <atomic>
#include <memory>
#include <optional>
#include <utility>
#include <variant>
#define CRANE_ARENA 1
#include "arena.h"
#include "small_vector.h"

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

  static Nat s(Nat a0) {
    return Nat(S{crane::arena_make_shared<Nat>(std::move(a0))});
  }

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

  static Tree<A> node(Tree<A> t1, A x, Tree<A> t2) {
    return Tree<A>(
        Node{crane::arena_make_shared<Tree<A>>(std::move(t1)), std::move(x),
             crane::arena_make_shared<Tree<A>>(std::move(t2))});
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

  Bool_ is_leaf() const {
    if (std::holds_alternative<typename Tree<A>::Leaf>(this->v())) {
      return Bool_::TRUE_;
    }
    return Bool_::FALSE_;
  }

  Nat size() const {
    if (std::holds_alternative<typename Tree<A>::Leaf>(this->v())) {
      return Nat::s(Nat::o());
    }
    const auto &[l, _, r] = std::get<typename Tree<A>::Node>(this->v());
    return Nat::s(l->size()).add(r->size());
  }

  Tree<A> mirror() const {
    if (std::holds_alternative<typename Tree<A>::Leaf>(this->v())) {
      return Tree<A>::leaf();
    }
    const auto &[l, x, r] = std::get<typename Tree<A>::Node>(this->v());
    return Tree<A>::node(r->mirror(), x, l->mirror());
  }
};
