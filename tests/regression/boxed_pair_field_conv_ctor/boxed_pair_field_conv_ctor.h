#pragma once
/// @file
/// A converting constructor rebuilds a `shared_ptr`-boxed `std::pair` field.
///
/// A constructor field that mentions the inductive being defined is held behind
/// a `shared_ptr`, and the converting constructor rebuilds it by handing the
/// pointee straight to `make_shared` at the destination type:
///
/// this-\>v_ = ENEG{v_0 ? std::make_shared\<std::pair\<T, Exp0\<T\>\>\>( deref
/// v_0) : nullptr};
///
/// For a boxed field whose type is another Crane inductive that works, because
/// the pointee type has a converting constructor of its own. For a boxed
/// `std::pair` it does not -- `std::pair`'s own converting constructor asks
/// each component to be constructible from the other's, and an erased component
/// is not.
///
/// This is the same hole the direct-field case closed, on the path that does
/// not ask the conversion helper: the boxed path allocates first and converts
/// never. `ESELF` is the control -- a boxed field whose pointee type converts
/// on its own -- and it sits in the same converting constructor.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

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
};

struct Dt {
  // TYPES
  struct DI {
    Nat a0;
  };

  struct DP {};

  using variant_t = std::variant<DI, DP>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Dt() {}

  explicit Dt(DI _v) : v_(std::move(_v)) {}

  explicit Dt(DP _v) : v_(_v) {}

  static Dt di(Nat a0) { return Dt(DI{std::move(a0)}); }

  static Dt dp() { return Dt(DP{}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

template <typename T> struct Exp0 {
  // TYPES
  struct EV {
    T a0;
  };

  struct ESELF {
    std::shared_ptr<Exp0<T>> a0;
  };

  struct ENEG {
    std::shared_ptr<std::pair<T, Exp0<T>>> a0;
  };

  using variant_t = std::variant<EV, ESELF, ENEG>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Exp0() {}

  explicit Exp0(EV _v) : v_(std::move(_v)) {}

  explicit Exp0(ESELF _v) : v_(std::move(_v)) {}

  explicit Exp0(ENEG _v) : v_(std::move(_v)) {}

  template <typename U>
  explicit Exp0(crane::source_node<Exp0<U>> _node)
      : v_([&](const Exp0<U> &_other) -> variant_t {
          if (std::holds_alternative<typename Exp0<U>::EV>(_other.v())) {
            const auto &[a0] = std::get<typename Exp0<U>::EV>(_other.v());
            return EV{[&]() -> T {
              if constexpr (crane_convertible<T, const U &>) {
                return crane_convert<T>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else if (
                  std::holds_alternative<typename Exp0<U>::ESELF>(_other.v())) {
            return ESELF{nullptr};
          } else {
            const auto &[a0] = std::get<typename Exp0<U>::ENEG>(_other.v());
            return ENEG{a0 ? std::make_shared<std::pair<T, Exp0<T>>>(
                                 crane_convert<std::pair<T, Exp0<T>>>(*a0))
                           : nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  Exp0(const Exp0<U> &_other) : Exp0(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](Exp0<T> &_to, const Exp0<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename Exp0<U>::ESELF>(&_from.v())) {
            if (_src->a0) {
              std::get<ESELF>(_to.v_mut())
                  .a0 = std::make_shared<Exp0<T>>(crane::node_of(*_src->a0));
              _pending.add(std::get<ESELF>(_to.v_mut()).a0, _src->a0);
            }
          }
        });
  }

  static Exp0<T> ev(T a0) { return Exp0<T>(EV{std::move(a0)}); }

  static Exp0<T> eself(crane::shared_child_slot<Exp0<T>> a0) {
    return Exp0<T>(ESELF{a0.take()});
  }

  static Exp0<T> eneg(std::pair<T, Exp0<T>> a0) {
    return Exp0<T>(ENEG{std::make_shared<std::pair<T, Exp0<T>>>(std::move(a0))});
  }

  // MANIPULATORS
  ~Exp0() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    if (std::holds_alternative<EV>(v_mut())) {
      return;
    }
    if (auto *_alt = std::get_if<ESELF>(&v_mut())) {
      if (!(_alt->a0 && _alt->a0.use_count() == 1)) {
        return;
      }
    }
    crane::small_vector<std::shared_ptr<Exp0<T>>> _stack = {};
    auto _drain = [&](variant_t &_v) {
      if (auto *_alt = std::get_if<ESELF>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          _stack.push_back(std::move(_alt->a0));
        }
      }
      if (auto *_alt = std::get_if<ENEG>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          _stack.push_back(
              std::make_shared<Exp0<T>>(std::move(_alt->a0->second)));
          _alt->a0.reset();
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

  Exp0(const Exp0 &) = default;
  Exp0 &operator=(const Exp0 &) = default;
  Exp0(Exp0 &&) = default;
  Exp0 &operator=(Exp0 &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  Nat depth() const {
    if (std::holds_alternative<EV>(this->v())) {
      return Nat::s(Nat::o());
    } else if (std::holds_alternative<ESELF>(this->v())) {
      return Nat::s(Nat::s(Nat::o()));
    } else {
      return Nat::s(Nat::s(Nat::s(Nat::o())));
    }
  }

  Nat run() const { return this->depth(); }
};

/// An expression over a type chosen by a value: its type erases, so the unit
/// converts between instantiations of `exp` and keeps the converting
/// constructor the driver instantiates at `crane::obj`.
Exp0<crane::obj> pick(bool b);
