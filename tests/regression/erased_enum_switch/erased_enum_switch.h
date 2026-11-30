#pragma once
/// @file
/// An existential whose witness type is erased to `std::any`, instantiated at
/// an enum-like inductive.  The callback body switches directly on the erased
/// scrutinee instead of casting it first:
///
/// {v
/// statement requires expression of integer type ('const std::any' invalid)
/// value of type 'Bool0' is not implicitly convertible to 'int'
/// v}

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

enum class Bool0;
struct Nat;
/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool0 { TRUE_, FALSE_ };

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O.
/// Numbers in nat can be denoted using a decimal notation;
/// e.g. `3%nat` abbreviates `S (S (S O))`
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
    const Nat *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        auto _cell = typename Nat::S(nullptr);
        Nat &_node =
            (_write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename Nat::S>(_node.v_mut()).a0;
        _loop_self = crane_raw(a0);
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct ErasedEnumSwitch {
  struct dep {
    // DATA
    crane::obj a;
    crane::fn<Nat(crane::obj)> a1;

    // ACCESSORS
    dep clone() const { return {a, a1}; }

    // CREATORS
    static dep d(crane::obj a, crane::fn<Nat(crane::obj)> a1) {
      return {std::move(a), std::move(a1)};
    }
  };

  template <typename T1, typename F0> static T1 dep_rect(F0 &&f, const dep &d) {
    const auto &[a0, a1] = d;
    return crane_any_cast<T1>(f(a0, a1));
  }

  template <typename T1, typename F0> static T1 dep_rec(F0 &&f, const dep &d) {
    return dep_rect<T1>(f, d);
  }

  static Nat run(const dep &d);
  static inline const Nat test =
      run(dep::d(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))),
                 crane::fn<Nat(crane::obj)>([](const crane::obj &n) -> Nat {
                   return crane::any_cast<Nat>(n);
                 })))
          .add(
          run(dep::d(Bool0::TRUE_,
                     crane::fn<Nat(crane::obj)>([](const crane::obj &b) -> Nat {
                       switch (crane::any_cast<Bool0>(b)) {
                       case Bool0::TRUE_: {
                         return Nat::s(Nat::o());
                       }
                       case Bool0::FALSE_: {
                         return Nat::o();
                       }
                       default:
                         std::unreachable();
                       }
                     }))));
};
