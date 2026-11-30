#pragma once
/// @file
/// A singleton class whose one method is polymorphic and takes no value
/// (`Fail M := fail : forall {X}, M X`) beside one whose method takes a
/// value.  The instance `FailOption := @None` is a construction, but of
/// `option`, not of the class: taking it for the class's construction
/// failed with the anomaly "gen_decls: eponymous record has 1 fields but
/// its constructor has 0 arguments".

#include "crane_fn.h"
#include "obj.h"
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
};

template <typename I>
concept Ret = requires {
  typename I::template M<crane::obj>;
  {
    I::template ret<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
};
template <typename I>
concept Fail = requires {
  typename I::template M<crane::obj>;
  {
    I::template fail<crane::obj>()
  } -> std::convertible_to<typename I::template M<crane::obj>>;
};

struct SingletonClassPolyMethod {
  /// @tparam _tcI0 instance of class Ret
  template <Ret _tcI0, typename T2>
  static typename _tcI0::template M<T2> ret(const T2 &x) {
    return _tcI0::template ret<T2>(x);
  }

  /// @tparam _tcI0 instance of class Fail
  template <Fail _tcI0, typename T2>
  static typename _tcI0::template M<T2> fail() {
    return _tcI0::template fail<T2>();
  }

  struct RetOption {
    template <typename CraneA0> using M = std::optional<CraneA0>;

    template <typename CraneA0> static std::optional<CraneA0> ret(CraneA0 x) {
      return std::make_optional<CraneA0>(std::move(x));
    }
  };

  static_assert(Ret<RetOption>);

  struct FailOption {
    template <typename CraneA0> using M = std::optional<CraneA0>;

    template <typename CraneA0> static std::optional<CraneA0> fail() {
      return std::optional<CraneA0>();
    }
  };

  static_assert(Fail<FailOption>);

  /// @tparam _tcI0 instance of class Fail
  /// @tparam _tcI1 instance of class Ret
  template <Fail _tcI0, Ret _tcI1>
  static typename _tcI0::template M<Nat> pick(bool b) {
    if (b) {
      return _tcI1::template ret<Nat>(Nat::s(Nat::o()));
    }
    return _tcI0::template fail<Nat>();
  }

  static inline const std::optional<Nat> picked_true =
      pick<FailOption, RetOption>(true);
  static inline const std::optional<Nat> picked_false =
      pick<FailOption, RetOption>(false);
};
