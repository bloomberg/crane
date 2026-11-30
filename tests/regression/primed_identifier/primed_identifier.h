#pragma once
/// @file
/// Crane bug: a Rocq identifier containing a prime is emitted verbatim into
/// C++, where `'`  is not an identifier character.
///
/// Both a user definition (twice_) and a Rocq-generated instance name
/// (Sized_nat_, from two instances of the same class on the same type) are
/// affected.
///
/// Expected: the prime is mangled, e.g. `twice_`.
/// Actual:   Nat twice'(const Nat\& n)
/// warning: missing terminating ' character
/// error: expected ';' after top level declarator
/// error: redefinition of 'twice'
///
/// The generated file's layout also collapses from the prime onward --
/// statements are jammed onto single lines -- so the pretty-printer is
/// reading the `'`  as an open quote too.
///
/// Seen in Vellvm as `Traversal::TFunctor_list'(h4)`.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct Nat;
struct Sized_nat_;

struct PrimedIdentifier {
  static Nat use(const Nat &n);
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

template <typename I, typename T>
concept Sized = requires {
  { I::size(std::declval<T>()) } -> std::convertible_to<Nat>;
};

/// @tparam _tcI0 instance of class Sized
template <typename _tcI0, typename T1>
  requires Sized<_tcI0, T1>
Nat size(const T1 &x0_) {
  return _tcI0::size(x0_);
}

struct Sized_nat_ {
  static Nat size(Nat n) { return Nat::s(std::move(n)); }
};

static_assert(Sized<Sized_nat_, Nat>);
Nat twice_(Nat n);
