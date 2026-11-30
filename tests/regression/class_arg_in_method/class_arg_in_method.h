#pragma once
/// @file
/// Crane bug: a class-typed argument is lifted to a template parameter for a
/// free function, but not when the function is emitted as a *member function*
/// of its first argument's inductive.
///
/// show_memory_bit takes an inductive first and a Params second, so Crane
/// makes it a member of `Memory_bit`.  The call site is already right --
///
/// x0_.template show_memory_bit\<_tcI0\>()
///
/// -- but the declaration still spells the class as a value parameter, and
/// Params is a concept:
///
/// Nat show_memory_bit(const Params \&pa) const { ... pa.width ... }
///
/// Expected: `template <Params _tcI0> Nat show_memory_bit() const`.
/// Actual:   error: expected 'auto' or 'decltype(auto)' after concept name
/// error: 'pa' is not a class, namespace, or enumeration
/// error: unused parameter 'pa' `-Werror,-Wunused-parameter`
///
/// This is what is left of `class_as_value_arg` after d77449c8: that test
/// covered a class *method*, and passes now.  Seen in Vellvm 15 times, on the
/// members of memory_bit and `dvalue_base` under `Context {Pa : Params}` --
/// show_memory_bit, `memory_bit_eq_dec`, `dtyp_of_dvalue_base`,
/// `dvalue_base_eq_dec`, `is_DVALUE_IX`, `dvalue_base_int_unsigned`.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct Nat;
struct Memory_bit;
template <typename I>
concept Params = requires {
  { I::width() } -> std::convertible_to<Nat>;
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

struct Memory_bit {
  // TYPES
  struct Byte {
    Nat b;
  };

  struct Ptr {
    Nat p;
  };

  using variant_t = std::variant<Byte, Ptr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Memory_bit() {}

  explicit Memory_bit(Byte _v) : v_(std::move(_v)) {}

  explicit Memory_bit(Ptr _v) : v_(std::move(_v)) {}

  static Memory_bit byte(Nat b) { return Memory_bit(Byte{std::move(b)}); }

  static Memory_bit ptr(Nat p) { return Memory_bit(Ptr{std::move(p)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  /// @tparam _tcI0 instance of class Params
  template <Params _tcI0> Nat show_memory_bit() const {
    if (std::holds_alternative<typename Memory_bit::Byte>(this->v())) {
      const auto &[b0] = std::get<typename Memory_bit::Byte>(this->v());
      return b0.add(_tcI0::width());
    } else {
      const auto &[p] = std::get<typename Memory_bit::Ptr>(this->v());
      return p;
    }
  }
};

struct ClassArgInMethod {
  /// @tparam _tcI0 instance of class Params
  template <Params _tcI0> static Nat use(const Memory_bit &x0_) {
    return x0_.template show_memory_bit<_tcI0>();
  }
};
