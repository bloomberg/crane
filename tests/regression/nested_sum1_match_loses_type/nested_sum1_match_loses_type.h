#pragma once
/// @file
/// A match three `inr1`s deep into a sum of event families loses the
/// scrutinee's type.
///
/// The first two levels are taken apart at the sum's own type; from the
/// third on, the payload is treated as a box --
/// `std::any_cast<Sum1<std::any, std::any, std::any>>(a00)` -- and the
/// binder it yields is a `std::any` the next level calls <tt>\.v()</tt> on:
///
/// error: no member named 'v' in 'std::any'
///
/// The runtime `Sum1` types both its payloads, so nothing is boxed; the
/// match lost the type after two levels.
///
/// Reported by the Vellvm-side session at install \#22, in exc_of_event
/// (Denotation.v:834), nine `inr1`s deep into CFGEtop.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <crane_itree.h>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;
template <typename ptr> struct Dvalue;
enum class AE;
enum class BE;
enum class CE;
template <typename ptr> struct FailE;
struct natParams;
using ptr = crane::obj;
template <typename I>
concept Params = requires {
  typename I::ptr;
} && (requires {
  {
    I::nullp()
  }
  -> std::convertible_to<typename I::ptr>;
} || requires {
  {
    I::nullp
  }
  -> std::convertible_to<typename I::ptr>;
});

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

template <typename ptr> struct Dvalue {
  // TYPES
  struct DP {
    ptr a0;
  };

  struct DU {};

  using variant_t = std::variant<DP, DU>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Dvalue() {}

  explicit Dvalue(DP _v) : v_(std::move(_v)) {}

  explicit Dvalue(DU _v) : v_(_v) {}

  template <typename CraneU>
  Dvalue(const Dvalue<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Dvalue<CraneU>::DP>(_other.v())) {
            const auto &[a0] =
                std::get<typename Dvalue<CraneU>::DP>(_other.v());
            return DP{[&]() -> ptr {
              if constexpr (crane_convertible<ptr, const CraneU &>) {
                return crane_convert<ptr>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            return DU{};
          }
        }()) {}

  static Dvalue<ptr> dp(ptr a0) { return Dvalue<ptr>(DP{std::move(a0)}); }

  static Dvalue<ptr> du() { return Dvalue<ptr>(DU{}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

enum class AE { A0 };
enum class BE { B0 };
enum class CE { C0 };

template <typename ptr> struct FailE {
  // DATA
  Dvalue<ptr> a0;

  // ACCESSORS
  FailE<ptr> clone() const { return {a0}; }

  template <typename CraneU> operator FailE<CraneU>() const { return {a0}; }

  // CREATORS
  static FailE<ptr> fail(Dvalue<ptr> a0) { return {std::move(a0)}; }
};

template <typename ptr, typename x>
using CFGEtop =
    Sum1<AE, Sum1<BE, Sum1<CE, FailE<ptr>, crane::obj>, crane::obj>, x>;

/// @tparam _tcI0 instance of class Params
template <Params _tcI0, typename T1>
std::optional<Dvalue<typename _tcI0::ptr>>
exc_of_event(const CFGEtop<typename _tcI0::ptr, T1> &e) {
  if (std::holds_alternative<typename std::decay_t<decltype(e)>::Inl1>(e.v())) {
    const auto &_x =
        std::get<typename std::decay_t<decltype(e)>::Inl1>(e.v()).a0;
    return std::optional<Dvalue<typename _tcI0::ptr>>();
  } else {
    const auto &s =
        std::get<typename std::decay_t<decltype(e)>::Inr1>(e.v()).a0;
    if (std::holds_alternative<typename std::decay_t<decltype(s)>::Inl1>(s.v())) {
      const auto &_x =
          std::get<typename std::decay_t<decltype(s)>::Inl1>(s.v()).a0;
      return std::optional<Dvalue<typename _tcI0::ptr>>();
    } else {
      const auto &s0 =
          std::get<typename std::decay_t<decltype(s)>::Inr1>(s.v()).a0;
      if (std::holds_alternative<typename std::decay_t<decltype(s0)>::Inl1>(
              s0.v())) {
        const auto &_x =
            std::get<typename std::decay_t<decltype(s0)>::Inl1>(s0.v()).a0;
        return std::optional<Dvalue<typename _tcI0::ptr>>();
      } else {
        const auto &f =
            std::get<typename std::decay_t<decltype(s0)>::Inr1>(s0.v()).a0;
        const auto &[a0] = f;
        return std::make_optional<Dvalue<typename _tcI0::ptr>>(a0);
      }
    }
  }
}

struct natParams {
  using ptr = Nat;

  static Nat nullp() { return Nat::o(); }
};

static_assert(Params<natParams>);

struct NestedSum1MatchLosesType {
  static inline const std::optional<Dvalue<typename natParams::ptr>> run =
      exc_of_event<natParams, std::monostate>(
          sum1_inr(sum1_inr(sum1_inr(FailE<Nat>::fail(Dvalue<Nat>::du())))));
};
