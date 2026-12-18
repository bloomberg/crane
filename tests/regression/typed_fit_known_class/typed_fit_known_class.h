#pragma once
/// @file
/// The typed-fit check under `CRANE_CHECK_IR` lets a pair of a known defect
/// class through by its structure (`Typed_checks.known_class`), whatever
/// declaration it is in: the test suite's allowlist names its declarations, and
/// a program of its own meets the same classes under names of its own. Found by
/// Ephyra round 24, which hit allowlisted classes under new declarations and
/// failed extraction.
///
/// - `event`: `trigger Ask` passes the family `askE` where the slot reads it
/// applied to its index;
/// - `carrier`: a class over a type constructor, `Measured F`, whose method is
/// called at `list`: the argument `list nat` is put in a slot spelled as the
/// instance's carrier applied, `app(ML)<nat>`.
///
/// Expected: extracts under `CRANE_CHECK_IR`; `answered = true`,
/// `measure_three = 3`.

#include "crane_fn.h"
#include "lazy.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <stdexcept>
#include <utility>
#include <variant>

struct Function {
  /// The identity function.
  static crane::obj Id_IFun(crane::obj e);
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

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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
};

/// The identity morphism for the object `a : obj` is written `id_ a`.
template <typename Obj, typename C> using Id_ = crane::fn<C(Obj)>;
template <typename Obj, typename C> using ReSum = C;

struct CategoryOps {
  template <typename Obj, typename C>
  static C id_(const std::type_identity_t<Id_<Obj, C>> &id_0, const Obj &x);
  template <typename Obj, typename C>
  static C resum(const Obj &_x, const Obj &_x0, C reSum);
  /// The instance weights on `ReSum_inl` (8) and `ReSum_inr` (9) are so that,
  /// if you have a list `E +' E +' F` (associated to the right:
  /// `E +' (E +' F)`), then the first one will be picked for the inclusion
  /// `E -< E +' E +' F`.
  template <typename Obj, typename C>
  static ReSum<Obj, C> ReSum_id(const std::type_identity_t<Id_<Obj, C>> &id_0,
                                const Obj &a);
};

/// The type `itree` is defined as the final coalgebra ("greatest fixed point")
/// of the functor `itreeF`.
template <typename E, typename R, typename itree> struct ItreeF {
  // TYPES
  struct RetF {
    R r;
  };

  struct TauF {
    itree t;
  };

  struct VisF {
    E x;
    crane::fn<itree(crane::obj)> e;
  };

  using variant_t = std::variant<RetF, TauF, VisF>;
  using crane_family_tag = void;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  ItreeF() {}

  explicit ItreeF(RetF _v) : v_(std::move(_v)) {}

  explicit ItreeF(TauF _v) : v_(std::move(_v)) {}

  explicit ItreeF(VisF _v) : v_(std::move(_v)) {}

  template <typename U0, typename U1, typename U2>
    requires crane_convertible<E, const U0 &> &&
             crane_convertible<R, const U1 &> &&
             crane_convertible<itree, const U2 &>
  ItreeF(const ItreeF<U0, U1, U2> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename ItreeF<U0, U1, U2>::RetF>(
                  _other.v())) {
            const auto &[r] =
                std::get<typename ItreeF<U0, U1, U2>::RetF>(_other.v());
            return RetF{[&]() -> R {
              if constexpr (crane_convertible<R, const U1 &>) {
                return crane_convert<R>(r);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else if (std::holds_alternative<typename ItreeF<U0, U1, U2>::TauF>(
                         _other.v())) {
            const auto &[t] =
                std::get<typename ItreeF<U0, U1, U2>::TauF>(_other.v());
            return TauF{[&]() -> itree {
              if constexpr (crane_convertible<itree, const U2 &>) {
                return crane_convert<itree>(t);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[x, e] =
                std::get<typename ItreeF<U0, U1, U2>::VisF>(_other.v());
            return VisF{
                [&]() -> E {
                  if constexpr (crane_convertible<E, const U0 &>) {
                    return crane_convert<E>(x);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                crane_convert<crane::fn<itree(crane::obj)>>(e)};
          }
        }()) {}

  static ItreeF<E, R, itree> retf(R r) {
    return ItreeF<E, R, itree>(RetF{std::move(r)});
  }

  static ItreeF<E, R, itree> tauf(itree t) {
    return ItreeF<E, R, itree>(TauF{std::move(t)});
  }

  static ItreeF<E, R, itree> visf(E x, crane::fn<itree(crane::obj)> e) {
    return ItreeF<E, R, itree>(VisF{std::move(x), std::move(e)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// We define non-recursive types such as `itreeF` using the `Variant` command.
/// The main practical difference from `Inductive` is that `Variant` does not
/// generate any induction schemes (which are unnecessary).
template <typename E, typename R> struct Itree {
  // TYPES
  template <typename S0 = Itree<E, R>> struct Go_ {
    ItreeF<E, R, S0> _observe;
  };

  using Go = Go_<>;
  using variant_t = std::variant<Go>;
  using crane_family_tag = void;

private:
  // DATA
  crane::lazy<variant_t> lazy_v_;

public:
  // CREATORS
  Itree() {}

  explicit Itree(Go _v)
      : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

  template <typename U0, typename U1>
    requires crane_convertible<E, const U0 &> &&
             crane_convertible<R, const U1 &>
  Itree(const Itree<U0, U1> &_other)
      : lazy_v_(
                 crane::lazy<variant_t>::converted_from(
                     _other.lazy_cell(), [=]() -> variant_t {
                       const auto &[_observe] =
                           std::get<typename Itree<U0, U1>::Go>(_other.v());
                       return Go{
                           crane_convert<ItreeF<E, R, Itree<E, R>>>(_observe)};
                     })) {}

  explicit Itree(crane::fn<variant_t()> _thunk)
      : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

  static Itree<E, R> go(ItreeF<E, R, Itree<E, R>> _observe) {
    return Itree<E, R>(crane::lazy<variant_t>(
        std::in_place, std::in_place_index<0>, std::move(_observe)));
  }

  explicit Itree(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

  template <typename F> static Itree<E, R> lazy_(F &&thunk) {
    return Itree<E, R>(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
  }

  // ACCESSORS
  const variant_t &v() const { return lazy_v_.force(); }

  const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }

  /// We wrap the primitive projection `observe_` in a function `observe`.
  const ItreeF<E, R, Itree<E, R>> &observe() const & {
    const auto &[observe_] = std::get<Go>(this->v());
    return observe_;
  }

  /// We wrap the primitive projection `observe_` in a function `observe`.
  ItreeF<E, R, Itree<E, R>> observe() const && {
    const auto &[observe_] = std::get<Go>(this->v());
    return observe_;
  }
};

/// These are meant to be imported qualified, e.g., `ITree::bind`,
/// `ITree::trigger`, to avoid ambiguity with identifiers of the same name (some
/// of which are overloaded generalizations of these).
struct ITree {
  /// `ITree::bind`: monadic composition, tree substitution, sequencing of
  /// computations. `bind t k` is also denoted by `t >>= k` and using
  /// "do-notation" `x <- t ;; k x`.
  template <typename E, typename T, typename U>
  static Itree<E, U> subst(std::type_identity_t<crane::fn<Itree<E, U>(T)>> k,
                           const Itree<E, T> &u) {
    auto &&_sv = u.observe();
    if (std::holds_alternative<typename ItreeF<E, T, Itree<E, T>>::RetF>(
            _sv.v())) {
      const auto &[r] =
          std::get<typename ItreeF<E, T, Itree<E, T>>::RetF>(_sv.v());
      return k(r);
    } else if (std::holds_alternative<typename ItreeF<E, T, Itree<E, T>>::TauF>(
                   _sv.v())) {
      const auto &[t] =
          std::get<typename ItreeF<E, T, Itree<E, T>>::TauF>(_sv.v());
      return Itree<E, U>::lazy_(
          [=, k = std::move(k)]() mutable -> typename Itree<E, U>::Go {
            return {ItreeF<E, U, Itree<E, U>>::tauf(
                subst<E, T, U>(std::move(k), t))};
          });
    } else {
      const auto &[e, h] =
          std::get<typename ItreeF<E, T, Itree<E, T>>::VisF>(_sv.v());
      return Itree<E, U>::go(ItreeF<E, U, Itree<E, U>>::visf(
          e, crane::fn<Itree<E, U>(crane::obj)>([=, h = h, k = std::move(k)](
                 const crane::obj &x) -> Itree<E, U> {
               return subst<E, T, U>(k, crane_call_erased(h, x));
             })));
    }
  }

  template <typename E, typename T, typename U>
  static Itree<E, U> bind(const Itree<E, T> &u,
                          std::type_identity_t<crane::fn<Itree<E, U>(T)>> k) {
    return subst<E, T, U>(std::move(k), u);
  }

  /// Atomic itrees triggering a single event.
  template <typename E, typename T>
  static Itree<E, T> trigger(crane::rebind_t<E, T> e) {
    return Itree<E, T>::go(ItreeF<E, T, Itree<E, T>>::visf(
        std::move(e),
        crane::fn<Itree<E, T>(crane::obj)>([](const crane::obj &x)
                                               -> Itree<E, T> {
          return Itree<E, T>::go(
              ItreeF<E, T, Itree<E, T>>::retf(crane_any_cast<T>(x)));
        })));
  }
};

/// The name of the category.
template <typename E, typename F> using IFun = crane::fn<F(E)>;

struct Subevent {
  template <typename E, typename F, typename T>
  static crane::rebind_t<F, T>
  subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h,
           crane::rebind_t<E, T> x);
};

template <typename I>
concept Measured = requires {
  typename I::template F<crane::obj>;
  {
    I::template measure<crane::obj>(
        std::declval<typename I::template F<crane::obj>>())
  } -> std::convertible_to<uint64_t>;
};

struct TypedFitKnownClass {
  enum class AskE { ASK };
  static inline const Itree<AskE, uint64_t> program = []() {
    return ITree::bind<AskE, uint64_t, uint64_t>(
        ITree::trigger<AskE, uint64_t>(Subevent::subevent<AskE, AskE, uint64_t>(
            CategoryOps::ReSum_id<crane::obj,
                                  crane::fn<crane::obj(crane::obj)>>(
                [](crane::obj) {
                  return crane_erase_global<Function::Id_IFun, crane::obj>();
                },
                crane::obj()),
            AskE::ASK)),
        [](uint64_t x) {
          // Built on the first call and immortal: every thread reads it without
          // touching its counts.
          static const auto resum_id = crane::immortal(CategoryOps::ReSum_id<
              crane::obj, crane::fn<crane::obj(crane::obj)>>(
              [](crane::obj) {
                return crane_erase_global<Function::Id_IFun, crane::obj>();
              },
              crane::obj()));
          return ITree::bind<AskE, uint64_t, uint64_t>(
              ITree::trigger<AskE, uint64_t>(
                  Subevent::subevent<AskE, AskE, uint64_t>(resum_id,
                                                           AskE::ASK)),
              [=](uint64_t y) {
                return Itree<AskE, uint64_t>::go(
                    ItreeF<AskE, uint64_t, Itree<AskE, uint64_t>>::retf(x + y));
              });
        });
  }();
  static std::optional<uint64_t> answer(uint64_t fuel,
                                        const Itree<AskE, uint64_t> &t);
  static inline const bool answered = []() -> bool {
    auto _cs = answer(100, program);
    if (_cs.has_value()) {
      const uint64_t &n = *_cs;
      return n == UINT64_C(6);
    } else {
      return false;
    }
  }();

  template <Measured MeasuredI, typename A>
  static uint64_t measure(typename MeasuredI::template F<A> x) {
    return MeasuredI::template measure<A>(std::move(x));
  }

  template <typename A> static uint64_t count(const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return 0;
    }
    const auto &[_, r] = std::get<typename List<A>::Cons>(l.v());
    return count<A>(*r) + 1;
  }

  struct ML {
    template <typename A0> using F = List<A0>;

    template <typename A0> static uint64_t measure(List<A0> a0) {
      return count<A0>(a0);
    }
  };

  static_assert(Measured<ML>);
  static uint64_t measure_list(const List<uint64_t> &l);
  static inline const uint64_t measure_three =
      measure_list(List<uint64_t>::of({1, 2, 3}));
};

template <typename Obj, typename C>
C CategoryOps::id_(const std::type_identity_t<Id_<Obj, C>> &id_0,
                   const Obj &x) {
  return id_0(x);
}

template <typename Obj, typename C>
C CategoryOps::resum(const Obj &, const Obj &, C reSum) {
  return reSum;
}

template <typename Obj, typename C>
ReSum<Obj, C>
CategoryOps::ReSum_id(const std::type_identity_t<Id_<Obj, C>> &id_0,
                      const Obj &a) {
  return id_<Obj, C>(id_0, a);
}

template <typename E, typename F, typename T>
crane::rebind_t<F, T>
Subevent::subevent(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h,
                   crane::rebind_t<E, T> x) {
  return crane_any_cast<crane::rebind_t<F, T>>(CategoryOps::resum(
      crane::obj(), crane::obj(), std::move(h))(std::move(x)));
}
