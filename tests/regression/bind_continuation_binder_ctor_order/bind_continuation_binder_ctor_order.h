#pragma once
/// @file
/// `bind_continuation_binder_from_class_field` widened so the element type has
/// {e two} class-dependent fields, with the class's second-declared one last in
/// the constructor: Params declares addr then tag, and `DAddr` takes
/// `tag -> addr -> dv P`.
///
/// {b What this file was built for, and what it is now.} The Vellvm-side
/// session built this and its neighbour `bind_continuation_binder_field_order`
/// as a {e pair} to characterise the carrier guess in
/// `Gen_decls.rewrite_ml_ast_types`: only the pair holds the element type fixed
/// while moving which associated type heads the class, so only the pair can
/// show that the emitted filler follows declaration order rather than the lost
/// type. That guess is deleted (crane `a290bbbab`), so the pair no longer
/// characterises anything.
///
/// It is kept, and kept as a pair, for a different and weaker reason that is
/// stated here rather than inherited: {b a deleted mechanism needs a test that
/// it stays deleted}, and declaration order is the only input the guess ever
/// read. If a future pass starts filling holes positionally again, these two
/// files disagree with each other before anything else in the corpus does. They
/// are regression tests for the {e absence} of a mechanism, not reductions of a
/// defect.
///
/// There is one thing here that is not merely a re-run. Two class-dependent
/// constructor fields in an order that does not match the class's is a
/// genuinely wider input than the single-field original, and it is the recovery
/// (`recover_fix_codomain` through `ml_app_result_type`) that has to answer it
/// now. A recovery that read a position rather than a type would pass the
/// original and fail this.
///
/// The control remains internal and eleven lines away: the `bind` {e outside}
/// the inline `fix`, over the same element type in the same emitted function,
/// holding the class, the monad instance, the plugin revision and the flags by
/// identity rather than by assertion.
///
/// Ported from the Vellvm session's
/// `src/crane/reductions/bind_continuation_binder_ctor_order` (`1341e658`),
/// unchanged in substance.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

using addr = crane::obj;
using tag = crane::obj;
template <typename I>
concept Monad = requires {
  typename I::template m<crane::obj>;
  {
    I::template ret<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
  {
    I::template bind<crane::obj, crane::obj>(
        std::declval<typename I::template m<crane::obj>>(),
        std::declval<crane::fn<typename I::template m<crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
};
template <typename I>
concept Params = requires {
  typename I::addr;
  typename I::tag;
} && (requires {
  {
    I::zero()
  }
  -> std::convertible_to<typename I::addr>;
} || requires {
  {
    I::zero
  }
  -> std::convertible_to<typename I::addr>;
}) &&
  (requires {
    {
      I::t0()
    }
    -> std::convertible_to<typename I::tag>;
  } || requires {
    {
      I::t0
    }
    -> std::convertible_to<typename I::tag>;
  });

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
};

/// Polymorphic lists and some operations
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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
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

  Nat length() const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = Nat::o();
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename Nat::S(nullptr);
        Nat &_node =
            _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename Nat::S>(_node.v_mut()).a0;
        cur = l_.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct Monad0 {
  template <Monad MonadI, typename T>
  static typename MonadI::template m<T> ret(const T &x);
  template <Monad MonadI, typename T, typename U, typename F1>
  static typename MonadI::template m<U> bind(typename MonadI::template m<T> x,
                                             F1 &&x0);
};

template <typename A> struct EOU {
  // TYPES
  struct Ok {
    A a0;
  };

  struct Err {
    Nat a0;
  };

  using variant_t = std::variant<Ok, Err>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  EOU() {}

  explicit EOU(Ok _v) : v_(std::move(_v)) {}

  explicit EOU(Err _v) : v_(std::move(_v)) {}

  template <typename CraneU>
  EOU(const EOU<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename EOU<CraneU>::Ok>(_other.v())) {
            const auto &[a0] = std::get<typename EOU<CraneU>::Ok>(_other.v());
            return Ok{[&]() -> A {
              if constexpr (crane_convertible<A, const CraneU &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] = std::get<typename EOU<CraneU>::Err>(_other.v());
            return Err{a0};
          }
        }()) {}

  static EOU<A> ok(A a0) { return EOU<A>(Ok{std::move(a0)}); }

  static EOU<A> err(Nat a0) { return EOU<A>(Err{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct EOU_monad {
  template <typename CraneA0> using m = EOU<CraneA0>;

  template <typename CraneA0> static EOU<CraneA0> ret(CraneA0 a) {
    return EOU<CraneA0>::ok(std::move(a));
  }

  template <typename CraneA0, typename CraneA1>
  static EOU<CraneA1> bind(EOU<CraneA0> m, crane::fn<EOU<CraneA1>(CraneA0)> k) {
    if (std::holds_alternative<typename EOU<CraneA0>::Ok>(m.v_mut())) {
      auto &[a] = std::get<typename EOU<CraneA0>::Ok>(m.v_mut());
      return k(std::move(a));
    } else {
      auto &[c] = std::get<typename EOU<CraneA0>::Err>(m.v_mut());
      return EOU<CraneA1>::err(std::move(c));
    }
  }
};

static_assert(Monad<EOU_monad>);

/// Two class-dependent fields, the second-declared one first in `DAddr`.
template <typename tag, typename addr> struct Dv {
  // TYPES
  struct DAddr {
    tag a0;
    addr a1;
  };

  struct DNum {
    Nat a0;
  };

  using variant_t = std::variant<DAddr, DNum>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Dv() {}

  explicit Dv(DAddr _v) : v_(std::move(_v)) {}

  explicit Dv(DNum _v) : v_(std::move(_v)) {}

  template <typename CraneU0, typename CraneU1>
  Dv(const Dv<CraneU0, CraneU1> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Dv<CraneU0, CraneU1>::DAddr>(
                  _other.v())) {
            const auto &[a0, a1] =
                std::get<typename Dv<CraneU0, CraneU1>::DAddr>(_other.v());
            return DAddr{
                [&]() -> tag {
                  if constexpr (crane_convertible<tag, const CraneU0 &>) {
                    return crane_convert<tag>(a0);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                [&]() -> addr {
                  if constexpr (crane_convertible<addr, const CraneU1 &>) {
                    return crane_convert<addr>(a1);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }()};
          } else {
            const auto &[a0] =
                std::get<typename Dv<CraneU0, CraneU1>::DNum>(_other.v());
            return DNum{a0};
          }
        }()) {}

  static Dv<tag, addr> daddr(tag a0, addr a1) {
    return Dv<tag, addr>(DAddr{std::move(a0), std::move(a1)});
  }

  static Dv<tag, addr> dnum(Nat a0) {
    return Dv<tag, addr>(DNum{std::move(a0)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Byte {
  // DATA
  Nat a0;

  // ACCESSORS
  Byte clone() const { return {a0}; }

  // CREATORS
  static Byte b(Nat a0) { return {std::move(a0)}; }
};

template <Params ParamsI>
EOU<Dv<typename ParamsI::tag, typename ParamsI::addr>>
bytes_to_dv(const Nat &n, const List<Byte> &bs) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    return EOU_monad::template ret<
        Dv<typename ParamsI::tag, typename ParamsI::addr>>(
        Dv<typename ParamsI::tag, typename ParamsI::addr>::dnum(Nat::o()));
  } else {
    const auto &[k] = std::get<Nat::S>(n.v());
    const Nat &k_value = *k;
    if (std::holds_alternative<List<Byte>::Nil>(bs.v())) {
      return EOU_monad::template ret<
          Dv<typename ParamsI::tag, typename ParamsI::addr>>(
          Dv<typename ParamsI::tag, typename ParamsI::addr>::daddr(
              ParamsI::t0(), ParamsI::zero()));
    } else {
      const auto &[b, rest] = std::get<List<Byte>::Cons>(bs.v());
      const List<Byte> &rest_value = *rest;
      const auto &[v] = b;
      auto go_impl = [=, k_value = k_value](auto &_self_go, List<Nat> ds,
                                            List<Byte> bs0)
          -> EOU<List<Dv<typename ParamsI::tag, typename ParamsI::addr>>> {
        if (std::holds_alternative<List<Nat>::Nil>(ds.v_mut())) {
          return EOU_monad::template ret<
              List<Dv<typename ParamsI::tag, typename ParamsI::addr>>>(
              List<Dv<typename ParamsI::tag, typename ParamsI::addr>>::nil());
        } else {
          auto &[_, ds_] = std::get<List<Nat>::Cons>(ds.v_mut());
          const List<Nat> &ds_value_ = *ds_;
          return EOU_monad::template bind<
              Dv<typename ParamsI::tag, typename ParamsI::addr>,
              List<Dv<typename ParamsI::tag, typename ParamsI::addr>>>(
              bytes_to_dv<ParamsI>(k_value, bs0),
              [=, ds_value_ = ds_value_](
                  const Dv<typename ParamsI::tag, typename ParamsI::addr> &f) {
                return EOU_monad::template bind<
                    List<Dv<typename ParamsI::tag, typename ParamsI::addr>>,
                    List<Dv<typename ParamsI::tag, typename ParamsI::addr>>>(
                    _self_go(_self_go, ds_value_, bs0),
                    [=, f = f](const List<
                        Dv<typename ParamsI::tag, typename ParamsI::addr>> &r) {
                      return EOU_monad::template ret<List<
                          Dv<typename ParamsI::tag, typename ParamsI::addr>>>(
                          List<
                              Dv<typename ParamsI::tag,
                                 typename ParamsI::addr>>::cons(f, r));
                    });
              });
        }
      };
      auto go = [=, go_impl = std::move(go_impl)](List<Nat> ds,
                                                  List<Byte> bs0)
          -> EOU<List<Dv<typename ParamsI::tag, typename ParamsI::addr>>> {
        return go_impl(go_impl, std::move(ds), std::move(bs0));
      };
      return EOU_monad::template bind<
          List<Dv<typename ParamsI::tag, typename ParamsI::addr>>,
          Dv<typename ParamsI::tag, typename ParamsI::addr>>(
          go(List<Nat>::cons(v, List<Nat>::nil()), rest_value),
          [](const List<Dv<typename ParamsI::tag, typename ParamsI::addr>> &r) {
            return EOU_monad::template ret<
                Dv<typename ParamsI::tag, typename ParamsI::addr>>(
                Dv<typename ParamsI::tag, typename ParamsI::addr>::dnum(
                    r.length()));
          });
    }
  }
}

struct natParams {
  using addr = Nat;
  using tag = bool;

  static Nat zero() { return Nat::o(); }

  constexpr static bool t0() { return true; }
};

static_assert(Params<natParams>);

struct BindContinuationBinderCtorOrder {
  static inline const EOU<Dv<natParams::tag, natParams::addr>> run =
      bytes_to_dv<natParams>(
          Nat::s(Nat::s(Nat::o())),
          List<Byte>::cons(Byte::b(Nat::s(Nat::o())), List<Byte>::nil()));
};

template <Monad MonadI, typename T>
typename MonadI::template m<T> Monad0::ret(const T &x) {
  return MonadI::template ret<T>(x);
}

template <Monad MonadI, typename T, typename U, typename F1>
typename MonadI::template m<U> Monad0::bind(typename MonadI::template m<T> x,
                                            F1 &&x0) {
  return MonadI::template bind<T, U>(std::move(x), x0);
}
