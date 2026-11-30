#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct Nat;
struct Ident;
/// Everything this file declares is written inside the struct `AstLike`,
/// its child module `Ident` colliding with <tt>Cls\.ident</tt>, and Keyed's
/// concept at the top of the file.  The concept names key, which as a
/// member of `AstLike` cannot come first: the struct's members name the
/// concept.  key moves out ahead of the concept, the only order in which
/// it can be read, and `AstLike` keeps a member alias of it, through which
/// `AstLike::key`, as `User` spells it, still names it.
using key = Nat;
template <typename I, typename A>
concept Keyed = requires {
  { I::key_of(std::declval<A>()) } -> std::convertible_to<key>;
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

/// Declared in a file other than `AstLike`, so that `AstLike`'s child
/// module `Ident` collides with it and `AstLike` is written as a struct.
struct Ident {
  // TYPES
  struct Global {
    Nat n;
  };

  struct Local {
    Nat n;
  };

  using variant_t = std::variant<Global, Local>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Ident() {}

  explicit Ident(Global _v) : v_(std::move(_v)) {}

  explicit Ident(Local _v) : v_(std::move(_v)) {}

  static Ident global(Nat n) { return Ident(Global{std::move(n)}); }

  static Ident local(Nat n) { return Ident(Local{std::move(n)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct AstLike {
  using key = ::key;
  static bool eq(const Nat &x0_, const Nat &x1_);

  struct keyed_nat {
    static key key_of(Nat n) { return n; }
  };

  static_assert(Keyed<keyed_nat, Nat>);

  /// @tparam _tcI0 instance of class Keyed
  template <typename _tcI0, typename T1>
    requires Keyed<_tcI0, T1>
  static bool same(const T1 &x, const T1 &y) {
    return AstLike::eq(_tcI0::key_of(x), _tcI0::key_of(y));
  }
};

Ident to_ident(const Nat &n);
const bool check = AstLike::template same<AstLike::keyed_nat, Nat>(
    Nat::s(Nat::s(Nat::s(Nat::o()))), Nat::s(Nat::s(Nat::s(Nat::o()))));
const AstLike::key first_key =
    Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))));
AstLike::key key_twice(Nat k);
const bool twice_first =
    key_twice(first_key).eqb(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(
        Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))))))))))));
