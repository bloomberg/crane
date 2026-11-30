#pragma once
/// @file
/// Crane bug: a module instantiation is emitted as a `using` alias before the
/// definition of the module it is applied to.
///
/// <tt>Lib3\.M := F Lib\.Ord</tt> becomes `using M = F<Ord>;` at line 115,
/// while
/// `struct Ord` -- from `Lib` -- is emitted at line 121.  Crane
/// forward-declares structs but not aliases, so nothing breaks the cycle.
///
/// Three files are needed: `Lib2` exists only to declare a `bump` clashing
/// with `Lib`'s, which forces both files to become structs rather than being
/// flattened into the top level, and that is what interleaves them with
/// `Lib3`.
///
/// Expected: `struct Ord` precedes `using M = F<Ord>`.
/// Actual:   error: use of undeclared identifier 'Ord'
/// error: use of undeclared identifier 'M'
///
/// Seen in Vellvm on `RM` (<tt>Module RM := FMapAVL\.Make(RawIDOrd)</tt>), 27
/// times,
/// plus the cascade behind it -- `FusedS` (23), `Res` (13), `global_env` (9),
/// `local_env` (6), `rmap` (3) all fail immediately after their own `using`
/// line because `RM` failed first.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct Nat;

struct Lib2 {
  static Nat bump0(const Nat &n);
};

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

struct Ord {
  using t = Nat;
  static inline const t zero = Nat::o();
};

Nat bump(const Nat &n);
template <typename M>
concept S = requires {
  typename M::t;
  requires (requires {
    {
      M::zero
    }
    -> std::convertible_to<typename M::t>;
  } || requires {
    {
      M::zero()
    }
    -> std::convertible_to<typename M::t>;
  });
};

template <S X> struct F {
  template <typename F0> static typename X::t twice(F0 &&f) {
    return f(f(X::zero));
  }
};

using M = F<Ord>;

struct CrossFileModuleRef {
  static inline const Nat use = M::twice(bump).add(Lib2::bump0(Nat::o()));
};
