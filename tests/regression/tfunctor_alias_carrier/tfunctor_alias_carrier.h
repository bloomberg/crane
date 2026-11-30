#pragma once
/// @file
/// Crane bug: `tfmap` at a carrier that is a type *alias*
/// (`texp T := T * exp T`) passes the alias template bare as the carrier.
///
/// Observed (e888c04f0), in `TFunctor_cmpxchg`:
/// tfmap\<TfunctorAliasCarrier::texp, std::any, std::any\>(..., c.c_ptr)
/// `tfmap`'s first template parameter is a plain `typename T1` (the
/// carrier at the current instantiation), so it should be
/// `texp<std::any>`.  (The `exp` field just above gets
/// `tfmap<exp<std::any>, std::any, std::any>`, correctly.)  Diagnostic:
/// error: no matching function for call to 'tfmap'
/// note: candidate template ignored: invalid explicitly-specified
/// argument for template parameter 'T1'
///
/// Reduced from Vellvm, <tt>Syntax/LLVMAst\.v:516</tt>
/// (`Definition texp : Set := T * exp`) and <tt>Syntax/Traversal\.v:591</tt>
/// `TFunctor_texp`, used by `TFunctor_cmpxchg` etc.:
/// <tt>Traversal::template tfmap\<texp, std::any, std::any\>(h4, f,
/// c\.c_ptr)</tt>
/// (28 errors on e888c04f0, most of what is left).

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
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
  /// @tparam _tcI0 instance of class TFunctor
  template <TFunctor _tcI0, typename T2, typename T3, typename F0>
  static typename _tcI0::template T<T3>
  tfmap(F0 &&f, typename _tcI0::template T<T2> x) {
    return _tcI0::template tfmap<T2, T3>(f, std::move(x));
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
              return Neg{
                  (e ? std::make_shared<exp<T>>(crane_convert<exp<T>>(*e))
                     : nullptr)};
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

  template <typename T1, typename T2, typename F0, typename F1>
    requires std::is_invocable_r_v<T2, F0 &, const T1 &>
  static T2 exp_rect(F0 &&f, F1 &&f0, const exp<T1> &e) {
    if (std::holds_alternative<typename exp<T1>::Lit>(e.v())) {
      const auto &[t0] = std::get<typename exp<T1>::Lit>(e.v());
      return f(t0);
    } else {
      const auto &[e1] = std::get<typename exp<T1>::Neg>(e.v());
      return f0(*e1, exp_rect<T1, T2>(f, f0, *e1));
    }
  }

  template <typename T1, typename T2, typename F0, typename F1>
  static T2 exp_rec(F0 &&f, F1 &&f0, const exp<T1> &e) {
    return exp_rect<T1, T2>(f, f0, e);
  }

  template <typename t> using texp = std::pair<t, exp<t>>;

  template <typename T> struct cmpxchg {
    texp<T> c_ptr;
    texp<T> c_new;

    // ACCESSORS
    template <typename CraneU> operator cmpxchg<CraneU>() const {
      return {crane_convert<texp<CraneU>>(c_ptr),
              crane_convert<texp<CraneU>>(c_new)};
    }
  };

  struct TFunctor_exp {
    template <typename CraneA0> using T = exp<CraneA0>;

    template <typename CraneA0, typename CraneA1>
    static exp<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f, exp<CraneA0> e) {
      if (std::holds_alternative<typename exp<CraneA0>::Lit>(e.v_mut())) {
        auto &[t0] = std::get<typename exp<CraneA0>::Lit>(e.v_mut());
        return exp<CraneA1>::lit(f(std::move(t0)));
      } else {
        auto &[e0] = std::get<typename exp<CraneA0>::Neg>(e.v_mut());
        return exp<CraneA1>::neg(TFunctor_exp::tfmap(std::move(f), *e0));
      }
    }
  };

  static_assert(TFunctor<TFunctor_exp>);

  template <TFunctor _tcI0> struct TFunctor_texp {
    template <typename CraneA0> using T = texp<CraneA0>;

    template <typename CraneA0, typename CraneA1>
    static texp<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f,
                               texp<CraneA0> pat) {
      auto [t, e] = std::move(pat);
      return std::make_pair(
          f(std::move(t)),
          _tcI0::template tfmap<CraneA0, CraneA1>(f, std::move(e)));
    }
  };

  struct TFunctor_cmpxchg {
    template <typename CraneA0> using T = cmpxchg<CraneA0>;

    template <typename CraneA0, typename CraneA1>
    static cmpxchg<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f,
                                  cmpxchg<CraneA0> c) {
      return cmpxchg<CraneA1>{TFunctor_texp<TFunctor_exp>::template tfmap<
          CraneA0, CraneA1>(f, c.c_ptr),
                              TFunctor_texp<TFunctor_exp>::template tfmap<
                                  CraneA0, CraneA1>(f, c.c_new)};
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
      c1.c_ptr.first.add(c1.c_new.first).eqb(
          Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))));
};
