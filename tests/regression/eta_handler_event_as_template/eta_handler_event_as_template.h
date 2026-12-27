#pragma once
/// @file
/// A natural transformation passed as a higher-order argument is eta-expanded
/// at the call site (`run base`). Vellvm has the same construct via
/// src/rocq/Semantics/InterpretationStack.v:79 (fused_intrinsic).
///
/// `run`'s `h` keeps its quantifier: it is a deduced `F0 &&` called with the
/// tag of the index it is applied at, `h(std::type_identity<T2>{}, e)(s)`, and
/// `base` passed for it is the generic lambda
/// `[]<typename T>(std::type_identity<T>, AE x0_) { return base<T1, T>(x0_); }`,
/// which forwards the index `base`'s result alone names.

#include <atomic>
#include <crane_itree.h>
#include <memory>
#include <stdexcept>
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

struct Monads {
  template <typename S, template <typename> class M, typename A>
  using stateT = crane::fn<M<std::pair<S, A>>(S)>;
};

enum class AE { A0 };
enum class FailE { THROW };
using st = Nat;
template <typename CraneTcArg>
using crane_carrier_tc_609e8855cd7ad294 = std::shared_ptr<ITree<CraneTcArg>>;

struct M {
  template <typename T1, typename T2>
  static Monads::stateT<st, crane_carrier_tc_609e8855cd7ad294, T2> base(AE) {
    return [](const Nat &s) {
      return itree_ret(std::make_pair(s, [&]() -> T2 {
        if constexpr (crane_convertible<T2, const Nat &>) {
          return crane_convert<T2>(s);
        } else {
          throw std::logic_error("unreachable: impossible dependent match "
                                 "branch");
        }
      }()));
    };
  }

  template <typename T1, typename T2, typename F0>
  static Monads::stateT<st, crane_carrier_tc_609e8855cd7ad294, T2> run(F0 &&h,
                                                                       AE e) {
    return [=](const Nat &s) { return h(std::type_identity<T2>{}, e)(s); };
  }

  template <typename T1, typename T2>
  static Monads::stateT<st, crane_carrier_tc_609e8855cd7ad294, T2> fused(AE e) {
    return run<T1, T2>(
        []<typename T>(std::type_identity<T>, AE x) { return base<T1, T>(x); },
        e);
  }

  static std::shared_ptr<ITree<std::pair<Nat, Nat>>> use(const Nat &n);
};
