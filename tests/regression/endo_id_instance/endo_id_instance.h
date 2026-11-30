#pragma once
/// @file
/// Crane bug (runtime): a definitional-class instance defined as a
/// polymorphic function (`Instance Endo_lit : Endo lit := @id lit`) is
/// emitted as `std::any_cast` of a lambda, which throws during static
/// initialisation.
///
/// Observed (a5d6c442b):
/// static inline const Endo\<lit\> Endo_lit = std::any_cast\<Endo\<lit\>\>(
/// [](const lit \&eta0_) { return Datatypes::id(eta0_); });
/// `std::any_cast<Endo<lit>>` applied to a lambda builds a `std::any`
/// holding the lambda's closure type and asks for a `std::function`, so
/// at startup:
/// libc++abi: terminating due to uncaught exception of type
/// std::bad_any_cast: bad any cast
/// The lambda should initialise the `Endo<lit>` (a `std::function`) directly.
///
/// Reduced from Vellvm, <tt>Syntax/Traversal\.v:203</tt>
/// (<tt>Instance Endo_tint_literal : Endo tint_literal | 50 := id\.</tt>): the
/// first thing the compiled Vellvm interpreter does is throw this, from a
/// global initialiser
/// (`std::any_cast<std::function<Tint_literal(Tint_literal)>>`).

#include "crane_fn.h"
#include <atomic>
#include <concepts>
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

struct Datatypes {
  template <typename T1> static T1 id(T1 x0);
};

template <typename I, typename T>
concept Endo = requires {
  { I::endo(std::declval<T>()) } -> std::convertible_to<T>;
};

struct EndoIdInstance {
  /// @tparam _tcI0 instance of class Endo
  template <typename _tcI0, typename T1>
    requires Endo<_tcI0, T1>
  static T1 endo(const T1 &x0_) {
    return _tcI0::endo(x0_);
  }

  struct lit {
    Nat sz;
    Nat x;
  };

  struct Endo_lit {
    static lit endo(lit a0) {
      return Datatypes::template id<lit>(std::move(a0));
    }
  };

  static_assert(Endo<Endo_lit, lit>);

  /// @tparam _tcI0 instance of class Endo
  template <typename _tcI0, typename T1>
    requires Endo<_tcI0, T1>
  static T1 bump(const T1 &x1_) {
    return _tcI0::endo(x1_);
  }

  static inline const lit l1 =
      bump<Endo_lit, lit>(lit{Nat::s(Nat::s(Nat::s(Nat::o()))),
                              Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))});
  static inline const bool is_seven =
      l1.sz.add(l1.x).eqb(
          Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))))));
};

template <typename T1> T1 Datatypes::id(T1 x0) { return x0; }
