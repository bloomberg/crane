#pragma once
/// @file
/// A call inside a tree's handler loop names none of its callee's template
/// arguments, the class instance included.
///
/// `exc_of_event` is declared `template <typename _tcI0, typename T1 = void>`
/// -- the Params instance, then the event index `X`, which nothing
/// deduces.  Inside `run_exc`'s `VisF` branch it is called as
///
/// auto _cs1 = exc_of_event(e);
///
/// error: no matching function for call to 'exc_of_event'
///
/// and `_tcI0` can only be named.  It takes the event type to be a sum of
/// families behind a `Definition` (`CFGEtop := OtherE +' FailE`); with a
/// single family the call is `exc_of_event<_tcI0, T1>(e)`.
///
/// Reproduces the Vellvm-side session's `exc_of_event` (Denotation.v:832),
/// called from `run_exc`; `handle_bot` is the same shape.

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
template <typename A, typename B> struct Sum;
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

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    A a0;
  };

  struct Inr {
    B a0;
  };

  using variant_t = std::variant<Inl, Inr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum() {}

  explicit Sum(Inl _v) : v_(std::move(_v)) {}

  explicit Sum(Inr _v) : v_(std::move(_v)) {}

  template <typename CraneU0, typename CraneU1>
  Sum(const Sum<CraneU0, CraneU1> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Sum<CraneU0, CraneU1>::Inl>(
                  _other.v())) {
            const auto &[a0] =
                std::get<typename Sum<CraneU0, CraneU1>::Inl>(_other.v());
            return Inl{[&]() -> A {
              if constexpr (crane_convertible<A, const CraneU0 &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] =
                std::get<typename Sum<CraneU0, CraneU1>::Inr>(_other.v());
            return Inr{[&]() -> B {
              if constexpr (crane_convertible<B, const CraneU1 &>) {
                return crane_convert<B>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Denot {
  template <typename ptr> struct dvalue {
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
    dvalue() {}

    explicit dvalue(DP _v) : v_(std::move(_v)) {}

    explicit dvalue(DU _v) : v_(_v) {}

    template <typename CraneU>
    dvalue(const dvalue<CraneU> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename dvalue<CraneU>::DP>(_other.v())) {
              const auto &[a0] =
                  std::get<typename dvalue<CraneU>::DP>(_other.v());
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

    static dvalue<ptr> dp(ptr a0) { return dvalue<ptr>(DP{std::move(a0)}); }

    static dvalue<ptr> du() { return dvalue<ptr>(DU{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename ptr> using exc = dvalue<ptr>;

  template <typename ptr> struct FailE {
    // DATA
    dvalue<ptr> a0;

    // ACCESSORS
    FailE<ptr> clone() const { return {a0}; }

    template <typename CraneU> operator FailE<CraneU>() const { return {a0}; }

    // CREATORS
    static FailE<ptr> fail(dvalue<ptr> a0) { return {std::move(a0)}; }
  };

  struct OtherE {
    // DATA
    Nat a0;

    // ACCESSORS
    OtherE clone() const { return {a0}; }

    // CREATORS
    static OtherE other(Nat a0) { return {std::move(a0)}; }
  };

  template <typename ptr, typename x>
  using CFGEtop = Sum1<OtherE, FailE<ptr>, x>;
  template <typename ptr, typename r> using CFGtop = std::shared_ptr<ITree<r>>;

  /// @tparam _tcI0 instance of class Params
  template <Params _tcI0, typename T1>
  static std::optional<exc<typename _tcI0::ptr>>
  exc_of_event(const CFGEtop<typename _tcI0::ptr, T1> &e) {
    if (std::holds_alternative<typename std::decay_t<decltype(e)>::Inl1>(e.v())) {
      const auto &_x =
          std::get<typename std::decay_t<decltype(e)>::Inl1>(e.v()).a0;
      return std::optional<dvalue<typename _tcI0::ptr>>();
    } else {
      const auto &f =
          std::get<typename std::decay_t<decltype(e)>::Inr1>(e.v()).a0;
      const auto &[a0] = f;
      return std::make_optional<dvalue<typename _tcI0::ptr>>(a0);
    }
  }

  /// @tparam _tcI0 instance of class Params
  template <Params _tcI0, typename T1>
  static CFGtop<typename _tcI0::ptr, Sum<exc<typename _tcI0::ptr>, T1>>
  run_exc(const CFGtop<typename _tcI0::ptr, T1> &t) {
    return itree_iter(
        [](const std::shared_ptr<ITree<T1>> &u)
            -> std::shared_ptr<ITree<Sum<std::shared_ptr<ITree<T1>>, Sum<exc<typename _tcI0::ptr>, T1>>>> {
          auto _cs = u->observe();
          if (std::holds_alternative<typename ITree<T1>::Ret>(_cs)) {
            T1 a = std::get_if<typename ITree<T1>::Ret>(&_cs)->value;
            return itree_ret(Sum<std::shared_ptr<ITree<T1>>,
                                 Sum<dvalue<typename _tcI0::ptr>, T1>>::inr(
                Sum<dvalue<typename _tcI0::ptr>, T1>::inr(std::move(a))));
          } else if (std::holds_alternative<typename ITree<T1>::Tau>(_cs)) {
            auto u_ = std::get_if<typename ITree<T1>::Tau>(&_cs)->next;
            return itree_ret(
                Sum<std::shared_ptr<ITree<T1>>,
                    Sum<dvalue<typename _tcI0::ptr>, T1>>::inl(std::move(u_)));
          } else {
            auto e = crane_event_as<
                Sum1<OtherE, FailE<typename _tcI0::ptr>, crane::obj>>(
                std::get_if<typename ITree<T1>::Vis>(&_cs)->effect);
            auto k = std::get_if<typename ITree<T1>::Vis>(&_cs)->cont;
            auto _cs1 = exc_of_event<_tcI0>(e);
            if (_cs1.has_value()) {
              const dvalue<typename _tcI0::ptr> &x = *_cs1;
              return itree_ret(Sum<std::shared_ptr<ITree<T1>>,
                                   Sum<dvalue<typename _tcI0::ptr>, T1>>::inr(
                  Sum<dvalue<typename _tcI0::ptr>, T1>::inl(x)));
            } else {
              return itree_vis(
                  std::move(e), [=, k = std::move(k)](const auto &y) {
                    return itree_ret(
                        Sum<std::shared_ptr<ITree<T1>>,
                            Sum<dvalue<typename _tcI0::ptr>, T1>>::inl(
                            crane_call_erased(k, y)));
                  });
            }
          }
        },
        t);
  }
};

struct natParams {
  using ptr = Nat;

  static Nat nullp() { return Nat::o(); }
};

static_assert(Params<natParams>);

struct HandlerLoopCallDropsInstance {
  static std::shared_ptr<
      ITree<Sum<Denot::template exc<typename natParams::ptr>, Nat>>> run();
};
