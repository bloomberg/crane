#pragma once
/// @file
/// Crane bug: `tfmap` over an `option exp` record field (through the composed
/// instance `TFunctor (fun T => option (F T))`) names the carrier with its
/// inner type erased.
///
/// Observed (e0f2ef0eb), in `TFunctor_global`:
/// tfmap\<std::optional\<std::any\>, std::any, std::any\>( []() { return
/// [](..., std::optional\<exp\<std::any\>\> _x1) -\>
/// std::optional\<exp\<std::any\>\> { return
/// TFunctor_option\<exp\<std::any\>\>(...); }; }(), f, g.g_exp) The carrier is
/// `option (exp T)` at `T := std::any`, i.e. `std::optional<exp<std::any>>`,
/// not `std::optional<std::any>`. Diagnostic: error: no matching function for
/// call to 'tfmap' note: no known conversion from '(lambda)' to
/// 'std::type_identity_t\<TFunctor\<std::optional\<std::any\>\>\>' (The list
/// analogue, tfunctor_record_list_field, passes.)
///
/// Reduced from Vellvm, `Syntax/Traversal.v` `TFunctor_global` over
/// `LLVMAst.global`'s `g_exp : option exp`:
/// `Traversal::template tfmap<std::optional<std::any>, std::any, std::any>(...)`
/// -- one of Vellvm's seven remaining errors on e0f2ef0eb.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in nat can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`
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
    // Tail recursion as a loop.
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return true;
        } else {
          return false;
        }
      } else {
        const auto &[n_] = std::get<Nat::S>(_sv.v());
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return false;
        } else {
          const auto &[m_] = std::get<Nat::S>(cur_m->v());
          cur = n_.get();
          cur_m = m_.get();
        }
      }
    }
  }

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[p] = std::get<Nat::S>(_sv.v());
        auto _cell = Nat::S(nullptr);
        Nat &_node =
            _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<Nat::S>(_node.v_mut()).a0;
        cur = p.get();
        continue;
      }
    }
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

struct TfunctorRecordOptionField {
  template <TFunctor TFunctorI, typename U, typename V, typename F0>
  static typename TFunctorI::template T<V>
  tfmap(F0 &&f, typename TFunctorI::template T<U> x) {
    return TFunctorI::template tfmap<U, V>(f, std::move(x));
  }

  template <TFunctor TFunctorI> struct TFunctor_option {
    template <typename CraneA0>
    using T = std::optional<typename TFunctorI::template T<CraneA0>>;

    template <typename CraneA0, typename CraneA1>
    static std::optional<typename TFunctorI::template T<CraneA1>>
    tfmap(crane::fn<CraneA1(CraneA0)> f,
          std::optional<typename TFunctorI::template T<CraneA0>> ot) {
      if (ot.has_value()) {
        const typename TFunctorI::template T<CraneA0> &t = *ot;
        return std::make_optional<typename TFunctorI::template T<CraneA1>>(
            TFunctorI::template tfmap<CraneA0, CraneA1>(std::move(f), t));
      }
      return std::optional<typename TFunctorI::template T<CraneA1>>();
    }
  };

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

    template <typename CraneU>
    exp(const exp<CraneU> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename exp<CraneU>::Lit>(_other.v())) {
              const auto &[t] = std::get<typename exp<CraneU>::Lit>(_other.v());
              return Lit{[&]() -> T {
                if constexpr (crane_convertible<T, const CraneU &>) {
                  return crane_convert<T>(t);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else {
              const auto &[e] = std::get<typename exp<CraneU>::Neg>(_other.v());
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

  template <typename T, typename P, typename F0, typename F1>
    requires std::is_invocable_r_v<P, F0 &, const T &>
  static P exp_rect(F0 &&f, F1 &&f0, const exp<T> &e) {
    if (std::holds_alternative<typename exp<T>::Lit>(e.v())) {
      const auto &[t] = std::get<typename exp<T>::Lit>(e.v());
      return f(t);
    } else {
      const auto &[e0] = std::get<typename exp<T>::Neg>(e.v());
      return f0(*e0, exp_rect<T, P>(f, f0, *e0));
    }
  }

  template <typename T, typename P, typename F0, typename F1>
  static P exp_rec(F0 &&f, F1 &&f0, const exp<T> &e) {
    return exp_rect<T, P>(f, f0, e);
  }

  template <typename T> struct global {
    T g_typ;
    std::optional<exp<T>> g_exp;

    // ACCESSORS
    template <typename CraneU> operator global<CraneU>() const {
      return {[&]() -> CraneU {
                if constexpr (crane_convertible<CraneU, const T &>) {
                  return crane_convert<CraneU>(g_typ);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }(),
              std::optional<exp<CraneU>>(g_exp)};
    }
  };

  struct TFunctor_exp {
    template <typename CraneA0> using T = exp<CraneA0>;

    template <typename CraneA0, typename CraneA1>
    static exp<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f, exp<CraneA0> e) {
      if (std::holds_alternative<typename exp<CraneA0>::Lit>(e.v_mut())) {
        auto &[t] = std::get<typename exp<CraneA0>::Lit>(e.v_mut());
        return exp<CraneA1>::lit(f(std::move(t)));
      } else {
        auto &[e_] = std::get<typename exp<CraneA0>::Neg>(e.v_mut());
        return exp<CraneA1>::neg(TFunctor_exp::tfmap(std::move(f), *e_));
      }
    }
  };

  static_assert(TFunctor<TFunctor_exp>);

  struct TFunctor_global {
    template <typename CraneA0> using T = global<CraneA0>;

    template <typename CraneA0, typename CraneA1>
    static global<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f,
                                 global<CraneA0> g) {
      return global<CraneA1>{
          f(g.g_typ),
          TFunctor_option<TFunctor_exp>::template tfmap<CraneA0, CraneA1>(
              f, g.g_exp)};
    }
  };

  static_assert(TFunctor<TFunctor_global>);
  static inline const global<Nat> g0 = global<Nat>{
      Nat::s(Nat::o()),
      std::make_optional<exp<Nat>>(exp<Nat>::lit(Nat::s(Nat::s(Nat::o()))))};
  static inline const global<Nat> g1 =
      TFunctor_global::template tfmap<Nat, Nat>(
          [](const Nat &x) { return Nat::s(x); },
          g0);
  static inline const bool is_five = []() -> bool {
    if (g1.g_exp.has_value()) {
      const exp<Nat> &e = *g1.g_exp;
      if (std::holds_alternative<exp<Nat>::Lit>(e.v())) {
        const auto &[n] = std::get<exp<Nat>::Lit>(e.v());
        return g1.g_typ.add(n).eqb(
            Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))));
      } else {
        return false;
      }
    } else {
      return false;
    }
  }();
};
