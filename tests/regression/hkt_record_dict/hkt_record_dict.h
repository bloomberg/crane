#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <optional>
#include <type_traits>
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

/// The same higher-kinded signature as a `Record` rather than a `Class`. The
/// record's parameter is emitted as a plain `typename F` but its field type is
/// spelled `F<std::any>`, and the accessor treats the dictionary *value* as a
/// scope (`f::template fmd<...>`).
struct HktRecordDict {
  template <typename F> struct FnD {
    crane::fn<F(crane::fn<crane::obj(crane::obj)>, F)> fmd;

    // ACCESSORS
    template <typename U>
      requires crane_convertible<U, const F &>
    operator FnD<U>() const {
      return {crane_convert<crane::fn<U(crane::fn<crane::obj(crane::obj)>, U)>>(
          fmd)};
    }
  };

  template <template <typename> class F, typename A, typename G,
            typename B = std::invoke_result_t<G &, A &>>
  static F<B> fmd(const FnD<F<crane::obj>> &f, G &&x, F<A> x0) {
    return crane_container_cast<F<B>>(
        f.fmd(crane_erase_fn<crane::obj>(x),
              crane_container_cast<F<crane::obj>>(std::move(x0))));
  }

  static inline const FnD<std::optional<crane::obj>> optd =
      FnD<std::optional<crane::obj>>{[]<typename X>(const crane::fn<X(X)> &f,
                                                    const std::optional<X> &o)
                                         -> std::optional<crane::obj> {
        if (o.has_value()) {
          const auto &x = *o;
          return std::make_optional<X>(X(crane_call_erased(f, x)));
        } else {
          return std::optional<X>();
        }
      }};
  static inline const std::optional<Nat> ex = fmd<std::optional>(
      optd,
      [](const Nat &x) { return Nat::s(x); },
      std::make_optional<Nat>(Nat::s(Nat::o())));
};
