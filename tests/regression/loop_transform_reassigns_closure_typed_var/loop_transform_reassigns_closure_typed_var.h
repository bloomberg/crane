#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in nat can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`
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

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[p] = std::get<Nat::S>(_sv.v());
        auto _cell = Nat::S(nullptr);
        Nat &_node =
            _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<Nat::S>(_node.v_mut()).a0;
        cur = p.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

template <typename A> struct Lst {
  // TYPES
  struct Nil {};

  struct Cons {
    A x;
    std::shared_ptr<Lst<A>> xs;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Lst() {}

  explicit Lst(Nil _v) : v_(_v) {}

  explicit Lst(Cons _v) : v_(std::move(_v)) {}

  static Lst<A> nil() { return Lst<A>(Nil{}); }

  static Lst<A> cons(A x, crane::shared_child_slot<Lst<A>> xs) {
    return Lst<A>(Cons{std::move(x), xs.take()});
  }

  // MANIPULATORS
  ~Lst() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Lst<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->xs && _alt->xs.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->xs);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Lst<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Lst(const Lst &) = default;
  Lst &operator=(const Lst &) = default;
  Lst(Lst &&) = default;
  Lst &operator=(Lst &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  /// The callable takes a membership proof, so the recursive call cannot pass
  /// it through unchanged.
  template <typename T1> Lst<T1> map_In(crane::fn<T1(A)> f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Lst<T1>> _root{};
    std::shared_ptr<Lst<T1>> *_write = nullptr;
    const Lst<A> *cur = this;
    crane::fn<T1(A)> cur_f = std::move(f);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename Lst<A>::Nil>(_sv.v())) {
        auto _value = Lst<T1>::nil();
        (_write ? *(*_write = std::make_shared<Lst<T1>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename Lst<A>::Cons>(_sv.v());
        const Lst<A> &xs_value = *xs;
        auto _cell = typename Lst<T1>::Cons(cur_f(x), nullptr);
        Lst<T1> &_node =
            _write ? *(*_write = std::make_shared<Lst<T1>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename Lst<T1>::Cons>(_node.v_mut()).xs;
        cur = &xs_value;
        cur_f = [=](const A &y) { return cur_f(y); };
        continue;
      }
    }
    return std::move(*_root);
  }

  Lst<Nat> go(Nat n) const {
    return this->template map_In<Nat>(
        [=, n = std::move(n)](const Nat &x) { return x.add(n); });
  }
};

/// Takes a `unit` so that Crane leaves it a free function and something
/// concrete instantiates map_In.
Lst<Nat> run();
