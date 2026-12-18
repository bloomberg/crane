#pragma once
/// @file
/// Crane bug (runtime): inside a definitional-class instance over an alias
/// `mcfg T := @modul T (cfg T)`
/// (`ConvertTyp_mcfg : ConvertTyp mcfg := fun k => tfmap ...`), the `tfmap`
/// carrier is written with the inner `cfg T` erased:
/// `modul<std::any, std::any>` instead of `modul<std::any, cfg<std::any>>` (=
/// `mcfg<std::any>`).
///
/// Observed (post-interp_state_after_interp HEAD): static inline const
/// ConvertTyp\<mcfg\> ConvertTyp_mcfg = []() { return [](Nat k, mcfg\<Nat\>
/// eta0_) { return tfmap\<modul\<std::any, std::any\>, Nat, Nat\>( []() {
/// return [](..., const auto \&_x1) -\> modul\<std::any, cfg\<std::any\>\>
/// {...}; }(), ... It compiles; at run time the conversion between the two
/// modul instantiations any_casts a `cfg` out of a `std::any` that does not
/// hold one: libc++abi: terminating due to uncaught exception of type
/// std::bad_any_cast: bad any cast Calling `tfmap` at `mcfg nat` directly (not
/// through the class instance) runs correctly.
///
/// Reduced from Vellvm, `Syntax/TypToDtyp.v:341` (`ConvertTyp_mcfg`),
/// `Syntax/CFG.v:57-73` (`modul`, `mcfg := @modul cfg`) and
/// `Syntax/Traversal.v:883` (`TFunctor_mcfg`): with the let-bound family
/// hand-fixed, the Vellvm binary throws this from `TypToDtyp::convert_types`
/// (`Traversal::tfmap<modul<std::any, std::any>, Typ, Dtyp>`).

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

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  template <typename U>
    requires crane_convertible<A, const U &>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
          }
        }()) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &>
  List<T1> map(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      auto _cell = typename List<T1>::Cons(f(a), nullptr);
      List<T1> &_node =
          _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
      cur = l0.get();
    }
    auto _value = List<T1>::nil();
    (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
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
template <typename I>
concept ConvertTyp = requires {
  typename I::template F<crane::obj>;
  {
    I::convert_typ(std::declval<Nat>(),
                   std::declval<typename I::template F<Nat>>())
  } -> std::convertible_to<typename I::template F<Nat>>;
};

struct TfunctorAliasOfApplied {
  template <TFunctor TFunctorI, typename U, typename V, typename F>
  static typename TFunctorI::template T<V>
  tfmap(F &&f, typename TFunctorI::template T<U> x) {
    return TFunctorI::template tfmap<U, V>(f, std::move(x));
  }

  struct TFunctor_list {
    template <typename A0> using T = List<A0>;

    template <typename A0, typename A1>
    static List<A1> tfmap(crane::fn<A1(A0)> a0, List<A0> a1) {
      return a1.template map<A1>(std::move(a0));
    }
  };

  static_assert(TFunctor<TFunctor_list>);

  template <TFunctor TFunctorI> struct TFunctor_list_ {
    template <typename A0> using T = List<typename TFunctorI::template T<A0>>;

    template <typename A0, typename A1>
    static List<typename TFunctorI::template T<A1>>
    tfmap(crane::fn<A1(A0)> f, List<typename TFunctorI::template T<A0>> a0) {
      return a0.template map<typename TFunctorI::template T<A1>>(
          [=, f = std::move(f)](typename TFunctorI::template T<A0> a1) {
            return TFunctorI::template tfmap<A0, A1>(f, std::move(a1));
          });
    }
  };

  template <typename T> struct cfg {
    T blk;

    // ACCESSORS
    template <typename U>
      requires crane_convertible<U, const T &>
    operator cfg<U>() const {
      return {[&]() -> U {
        if constexpr (crane_convertible<U, const T &>) {
          return crane_convert<U>(blk);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }
  };

  template <typename T, typename FnBody> struct definition {
    T df_ty;
    FnBody df_body;

    // ACCESSORS
    template <typename U0, typename U1>
      requires crane_convertible<U0, const T &> &&
               crane_convertible<U1, const FnBody &>
    operator definition<U0, U1>() const {
      return {[&]() -> U0 {
                if constexpr (crane_convertible<U0, const T &>) {
                  return crane_convert<U0>(df_ty);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }(),
              [&]() -> U1 {
                if constexpr (crane_convertible<U1, const FnBody &>) {
                  return crane_convert<U1>(df_body);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
    }
  };

  template <typename T, typename FnBody> struct modul {
    List<definition<T, FnBody>> m_defs;

    // ACCESSORS
    template <typename U0, typename U1>
      requires crane_convertible<U0, const T &> &&
               crane_convertible<U1, const FnBody &>
    operator modul<U0, U1>() const {
      return {crane_convert<List<definition<U0, U1>>>(m_defs)};
    }
  };

  template <typename T> using mcfg = modul<T, cfg<T>>;

  struct TFunctor_cfg {
    template <typename A0> using T = cfg<A0>;

    template <typename A0, typename A1>
    static cfg<A1> tfmap(crane::fn<A1(A0)> f, cfg<A0> c) {
      return cfg<A1>{f(std::move(c).blk)};
    }
  };

  static_assert(TFunctor<TFunctor_cfg>);

  template <TFunctor TFunctorI> struct TFunctor_definition {
    template <typename A0>
    using T = definition<A0, typename TFunctorI::template T<A0>>;

    template <typename A0, typename A1>
    static definition<A1, typename TFunctorI::template T<A1>>
    tfmap(crane::fn<A1(A0)> f,
          definition<A0, typename TFunctorI::template T<A0>> d) {
      return definition<A1, typename TFunctorI::template T<A1>>{
          f(d.df_ty), TFunctorI::template tfmap<A0, A1>(f, d.df_body)};
    }
  };

  template <TFunctor TFunctorI, TFunctor TFunctorI0> struct TFunctor_mcfg {
    template <typename A0>
    using T = modul<A0, typename TFunctorI::template T<A0>>;

    template <typename A0, typename A1>
    static modul<A1, typename TFunctorI::template T<A1>>
    tfmap(crane::fn<A1(A0)> f,
          modul<A0, typename TFunctorI::template T<A0>> p) {
      return modul<A1, typename TFunctorI::template T<A1>>{
          TFunctor_list_<TFunctorI0>::template tfmap<A0, A1>(
              std::move(f), std::move(p).m_defs)};
    }
  };

  template <ConvertTyp ConvertTypI>
  static typename ConvertTypI::template F<Nat>
  convert_typ(const Nat &x, typename ConvertTypI::template F<Nat> x0) {
    return ConvertTypI::convert_typ(x, std::move(x0));
  }

  struct ConvertTyp_mcfg {
    template <typename A0> using F = mcfg<A0>;

    static mcfg<Nat> convert_typ(Nat k, mcfg<Nat> a0) {
      return TFunctor_mcfg<TFunctor_cfg,
                           TFunctor_definition<TFunctor_cfg>>::template tfmap<
          Nat, Nat>(
          [=, k = std::move(k)](const Nat &n) { return n.add(k); },
          std::move(a0));
    }
  };

  static_assert(ConvertTyp<ConvertTyp_mcfg>);
  static mcfg<Nat> convert(const modul<Nat, cfg<Nat>> &m);
  static inline const mcfg<Nat> m0 =
      modul<Nat, cfg<Nat>>{List<definition<Nat, cfg<Nat>>>::cons(
          definition<Nat, cfg<Nat>>{Nat::s(Nat::o()),
                                    cfg<Nat>{Nat::s(Nat::s(Nat::o()))}},
          List<definition<Nat, cfg<Nat>>>::nil())};
  static inline const Nat total = []() {
    auto &&_sv = convert(m0).m_defs;
    if (std::holds_alternative<List<definition<Nat, cfg<Nat>>>::Nil>(_sv.v())) {
      return Nat::o();
    } else {
      const auto &[d, _] =
          std::get<List<definition<Nat, cfg<Nat>>>::Cons>(_sv.v());
      return d.df_ty.add(d.df_body.blk);
    }
  }();
  static inline const bool is_five =
      total.eqb(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))));
};
