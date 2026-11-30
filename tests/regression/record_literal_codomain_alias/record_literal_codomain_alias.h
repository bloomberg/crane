#pragma once
/// @file
/// A record field whose type is a function returning an alias of a
/// function type, `nat -> pred nat`, is the curried
/// `crane::fn<pred<Nat>(Nat)>`.  A record literal fills it with the
/// two-argument lambda the term is written as, split by the field's type
/// into a lambda returning a lambda, as the same lambda passed to a
/// parameter of that type is split by the parameter's: whole, it converts
/// only through the currying adapter `crane::fn` has when
/// `CRANE_STRICT_ARITY` is off.

#include "crane_fn.h"
#include "fn.h"
#include <atomic>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct Nat;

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

  bool eqb(const Nat &m) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const Nat *_loop_self = this;
    const Nat *_loop_m = &m;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return true;
        } else {
          return false;
        }
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return false;
        } else {
          const auto &[a00] = std::get<typename Nat::S>(_loop_m->v());
          _loop_self = crane_raw(a0);
          _loop_m = crane_raw(a00);
        }
      }
    }
  }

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

struct RecordLiteralCodomainAlias {
  template <typename a> using pred = crane::fn<bool(a)>;

  template <typename F0> static bool use(F0 &&f) {
    return crane::apply2(f, Nat::s(Nat::o()), Nat::s(Nat::s(Nat::o())));
  }

  static inline const bool through_parameter = []() {
    return use([](Nat a) {
      return [=, a = std::move(a)](Nat b) {
        return a.add(std::move(b)).eqb(Nat::s(Nat::s(Nat::s(Nat::o()))));
      };
    });
  }();

  struct holder {
    crane::fn<pred<Nat>(Nat)> staged;
    Nat tag;
  };

  static inline const holder h = []() {
    return holder{
        [](Nat a) {
          return [=, a = std::move(a)](Nat b) {
            return a.add(std::move(b)).eqb(Nat::s(Nat::s(Nat::s(Nat::o()))));
          };
        },
        Nat::o()};
  }();
  static inline const bool through_field =
      h.staged(Nat::s(Nat::o()))(Nat::s(Nat::s(Nat::o())));
};
