#pragma once
/// @file
/// Crane bug: `tfmap` at a carrier that is a type *alias*
/// (`texp T := T * exp T`) passes the alias template bare as the carrier.
///
/// Observed (e888c04f0), in `TFunctor_cmpxchg`:
/// tfmap\<TfunctorAliasCarrier::texp, std::any, std::any\>(..., c.c_ptr)
/// `tfmap`'s first template parameter is a plain `typename T1` (the carrier at
/// the current instantiation), so it should be `texp<std::any>`. (The `exp`
/// field just above gets `tfmap<exp<std::any>, std::any, std::any>`,
/// correctly.) Diagnostic: error: no matching function for call to 'tfmap'
/// note: candidate template ignored: invalid explicitly-specified argument for
/// template parameter 'T1'.
///
/// Reduced from Vellvm, `Syntax/LLVMAst.v:516`
/// (`Definition texp : Set := T * exp`) and `Syntax/Traversal.v:591`
/// `TFunctor_texp`, used by `TFunctor_cmpxchg` etc.:
/// `Traversal::template tfmap<texp, std::any, std::any>(h4, f, c.c_ptr)` (28
/// errors on e888c04f0, most of what is left).

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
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

  bool eqb(const Nat &m) const {
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (const auto *s = std::get_if<S>(&cur->v())) {
      const auto &[n_] = *s;
      if (std::holds_alternative<O>(cur_m->v())) {
        return false;
      }
      const auto &[m_] = std::get<S>(cur_m->v());
      cur = n_.get();
      cur_m = m_.get();
    }
    if (std::holds_alternative<O>(cur_m->v())) {
      return true;
    }
    return false;
  }

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *cur = this;
    while (const auto *s = std::get_if<S>(&cur->v())) {
      const auto &[p] = *s;
      auto _cell = S(nullptr);
      Nat &_node = _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                          : _root.emplace(std::move(_cell));
      _write = &std::get<S>(_node.v_mut()).a0;
      cur = p.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

template <typename I>
concept TFunctor = requires {
  typename I::template T<crane::obj>;
  {
    I::template tfmap<crane::obj, crane::obj>(
        std::declval<crane::fn<crane::obj(crane::obj)>>(),
        std::declval<typename I::template T<crane::obj>>())
  } -> std::convertible_to<typename I::template T<crane::obj>>;
};

struct TfunctorAliasCarrier {
  template <TFunctor TFunctorI, typename U, typename V, typename F>
  static typename TFunctorI::template T<V>
  tfmap(F &&f, typename TFunctorI::template T<U> x) {
    return TFunctorI::template tfmap<U, V>(f, std::move(x));
  }

  template <typename T> struct exp {
    // TYPES
    struct Lit {
      T t;
    };

    struct Neg {
      std::shared_ptr<exp<T>> e;
    };

    using variant_t = std::variant<Lit, Neg>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    exp() {}

    explicit exp(Lit _v) : v_(std::move(_v)) {}

    explicit exp(Neg _v) : v_(std::move(_v)) {}

    template <typename U>
      requires crane_convertible<T, const U &>
    exp(const exp<U> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename exp<U>::Lit>(_other.v())) {
              const auto &[t] = std::get<typename exp<U>::Lit>(_other.v());
              return Lit{[&]() -> T {
                if constexpr (crane_convertible<T, const U &>) {
                  return crane_convert<T>(t);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else {
              const auto &[e] = std::get<typename exp<U>::Neg>(_other.v());
              return Neg{e ? std::make_shared<exp<T>>(crane_convert<exp<T>>(*e))
                           : nullptr};
            }
          }()) {}

    static exp<T> lit(T t) { return exp<T>(Lit{std::move(t)}); }

    static exp<T> neg(crane::shared_child_slot<exp<T>> e) {
      return exp<T>(Neg{e.take()});
    }

    // MANIPULATORS
    ~exp() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<exp<T>> {
        if (auto *_alt = std::get_if<Neg>(&_v)) {
          if (_alt->e && _alt->e.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->e);
          }
        }
        return nullptr;
      };
      std::shared_ptr<exp<T>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    exp(const exp &) = default;
    exp &operator=(const exp &) = default;
    exp(exp &&) = default;
    exp &operator=(exp &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T, typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const T &>
  static P exp_rect(F &&lit, G &&neg, const exp<T> &e) {
    if (std::holds_alternative<typename exp<T>::Lit>(e.v())) {
      const auto &[t] = std::get<typename exp<T>::Lit>(e.v());
      return lit(t);
    } else {
      const auto &[e0] = std::get<typename exp<T>::Neg>(e.v());
      return neg(*e0, exp_rect<T, P>(lit, neg, *e0));
    }
  }

  template <typename T, typename P, typename F, typename G>
  static P exp_rec(F &&lit, G &&neg, const exp<T> &e) {
    return exp_rect<T, P>(lit, neg, e);
  }

  template <typename T> using texp = std::pair<T, exp<T>>;

  template <typename T> struct cmpxchg {
    texp<T> c_ptr;
    texp<T> c_new;

    // ACCESSORS
    template <typename U>
      requires crane_convertible<U, const T &>
    operator cmpxchg<U>() const {
      return {crane_convert<texp<U>>(c_ptr), crane_convert<texp<U>>(c_new)};
    }
  };

  struct TFunctor_exp {
    template <typename A0> using T = exp<A0>;

    template <typename A0, typename A1>
    static exp<A1> tfmap(crane::fn<A1(A0)> f, exp<A0> e) {
      if (std::holds_alternative<typename exp<A0>::Lit>(e.v_mut())) {
        auto &[t] = std::get<typename exp<A0>::Lit>(e.v_mut());
        return exp<A1>::lit(f(std::move(t)));
      } else {
        auto &[e_] = std::get<typename exp<A0>::Neg>(e.v_mut());
        return exp<A1>::neg(TFunctor_exp::tfmap(std::move(f), *e_));
      }
    }
  };

  static_assert(TFunctor<TFunctor_exp>);

  template <TFunctor TFunctorI> struct TFunctor_texp {
    template <typename A0> using T = texp<A0>;

    template <typename A0, typename A1>
    static texp<A1> tfmap(crane::fn<A1(A0)> f, texp<A0> pat) {
      auto [t, e] = std::move(pat);
      return std::make_pair(f(std::move(t)),
                            TFunctorI::template tfmap<A0, A1>(f, std::move(e)));
    }
  };

  struct TFunctor_cmpxchg {
    template <typename A0> using T = cmpxchg<A0>;

    template <typename A0, typename A1>
    static cmpxchg<A1> tfmap(crane::fn<A1(A0)> f, cmpxchg<A0> c) {
      return cmpxchg<A1>{
          TFunctor_texp<TFunctor_exp>::template tfmap<A0, A1>(f, c.c_ptr),
          TFunctor_texp<TFunctor_exp>::template tfmap<A0, A1>(f, c.c_new)};
    }
  };

  static_assert(TFunctor<TFunctor_cmpxchg>);
  static inline const cmpxchg<Nat> c0 = cmpxchg<Nat>{
      std::make_pair(Nat::s(Nat::o()), exp<Nat>::lit(Nat::s(Nat::o()))),
      std::make_pair(Nat::s(Nat::s(Nat::o())),
                     exp<Nat>::neg(exp<Nat>::lit(Nat::s(Nat::s(Nat::o())))))};
  static inline const cmpxchg<Nat> c1 =
      TFunctor_cmpxchg::template tfmap<Nat, Nat>(
          [](const Nat &x) { return Nat::s(x); },
          c0);
  static inline const bool is_five =
      c1.c_ptr.first.add(c1.c_new.first)
          .eqb(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))));
};
