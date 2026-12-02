#pragma once
/// @file
/// Crane bug: in a list literal of pairs whose second component is a
/// two-argument function alias
/// (`semantic_function := list nat -> option ptr -> itree E (nat + nat)`), the
/// inner cons cells spell the element type *curried* while the outer cells and
/// the alias are uncurried.
///
/// Observed (f049d191d): List\<std::pair\<Nat, std::function\<Itree\<T1,
/// Sum\<Nat, Nat\>\>(List\<Nat\>, std::optional\<ptr\>)\>\>\>::cons( // outer:
/// uncurried ..., List\<std::pair\<Nat,
/// std::function\<std::function\<Itree\<T1, Sum\<Nat,
/// Nat\>\>(std::optional\<ptr\>)\>(List\<Nat\>)\>\>\>::cons( // inner: curried
/// Diagnostics: error: no viable conversion from 'pair\<`...`,
/// function\<Itree\<FailE, Sum\<Nat, Nat\>\> (List\<Nat\>,
/// std::optional\<Nat\>)\>\>' to 'pair\<`...`,
/// std::function\<std::function\<Itree\<FailE, Sum\<Nat, Nat\>\>
/// (std::optional\<Nat\>)\> (List\<Nat\>)\>\>' error: no matching constructor
/// for initialization of 'std::function\<std::function\<Itree\<...\>\>
/// (std::optional\<Nat\>)\> (List\<Nat\>)\>' Needs the ingredients below (a
/// Params section, a subevent-constrained family, elements from a function
/// returning the alias mixed with a constant of the alias); a plain
/// two-argument alias in a five-element list does not reproduce it.
///
/// Reduced from Vellvm, `Semantics/IntrinsicsDefinitions.v:380, 629`
/// (`semantic_function`,
/// <tt>defined_intrinsics := [ (fabs_32_decl, pure_base_to_semantic llvm_fabs_f32) ; \.\.\. ; (va_start_decl, llvm_va_start) ; \.\.\. ]</tt>):
/// found behind Vellvm's last errors on f049d191d after hand-fixing them.
///
/// (Aside, not this test: a definition named `va_start` collides with the
/// \<cstdarg\> macro -- "too many arguments provided to function-like macro
/// invocation" -- so the constant here is called `my_vastart`.)

#include "crane_fn.h"
#include "lazy.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

struct Function {
  /// The identity function.
  static crane::obj Id_IFun(crane::obj e);
};

/// Empty_set is a datatype with no inhabitant
struct Empty_set {
  Empty_set() = delete;
};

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

/// The identity morphism for the object `a : obj` is written `id_ a`.
template <typename Obj, typename C> using Id_ = crane::fn<C(Obj)>;
template <typename Obj, typename C> using ReSum = C;

struct CategoryOps {
  template <typename Obj, typename C>
  static C id_(const std::type_identity_t<Id_<Obj, C>> &id_0, const Obj &x);
  template <typename Obj, typename C>
  static C resum(const Obj &_x, const Obj &_x0, C reSum);
  /// The instance weights on ReSum_inl (8) and ReSum_inr (9) are so that, if
  /// you have a list `E +' E +' F` (associated to the right: `E +' (E +' F)`),
  /// then the first one will be picked for the inclusion `E -< E +' E +' F`.
  template <typename Obj, typename C>
  static ReSum<Obj, C> ReSum_id(const std::type_identity_t<Id_<Obj, C>> &id_0,
                                const Obj &a);
};

/// The type itree is defined as the final coalgebra ("greatest fixed point") of
/// the functor itreeF.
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

  template <typename CraneU0, typename CraneU1, typename CraneU2>
  ItreeF(const ItreeF<CraneU0, CraneU1, CraneU2> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<
                  typename ItreeF<CraneU0, CraneU1, CraneU2>::RetF>(_other.v())) {
            const auto &[r] =
                std::get<typename ItreeF<CraneU0, CraneU1, CraneU2>::RetF>(
                    _other.v());
            return RetF{[&]() -> R {
              if constexpr (crane_convertible<R, const CraneU1 &>) {
                return crane_convert<R>(r);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else if (
              std::holds_alternative<
                  typename ItreeF<CraneU0, CraneU1, CraneU2>::TauF>(_other.v())) {
            const auto &[t] =
                std::get<typename ItreeF<CraneU0, CraneU1, CraneU2>::TauF>(
                    _other.v());
            return TauF{[&]() -> itree {
              if constexpr (crane_convertible<itree, const CraneU2 &>) {
                return crane_convert<itree>(t);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[x, e] =
                std::get<typename ItreeF<CraneU0, CraneU1, CraneU2>::VisF>(
                    _other.v());
            return VisF{
                [&]() -> E {
                  if constexpr (crane_convertible<E, const CraneU0 &>) {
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

/// We define non-recursive types such as itreeF using the `Variant` command.
/// The main practical difference from `Inductive` is that `Variant` does not
/// generate any induction schemes (which are unnecessary).
template <typename E, typename R> struct Itree {
  // TYPES
  template <typename CraneS0 = Itree<E, R>> struct Go_ {
    ItreeF<E, R, CraneS0> _observe;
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

  template <typename CraneU0, typename CraneU1>
  Itree(const Itree<CraneU0, CraneU1> &_other)
      : lazy_v_(crane::lazy<variant_t>::converted_from(
      _other.lazy_cell(), [=]() -> variant_t {
        const auto &[_observe] =
            std::get<typename Itree<CraneU0, CraneU1>::Go>(_other.v());
        return Go{crane_convert<ItreeF<E, R, Itree<E, R>>>(_observe)};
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

  /// We wrap the primitive projection observe_ in a function observe.
  const ItreeF<E, R, Itree<E, R>> &observe() const & {
    const auto &[observe_] = std::get<typename Itree<E, R>::Go>(this->v());
    return observe_;
  }

  /// We wrap the primitive projection observe_ in a function observe.
  ItreeF<E, R, Itree<E, R>> observe() const && {
    const auto &[observe_] = std::get<typename Itree<E, R>::Go>(this->v());
    return observe_;
  }
};

/// These are meant to be imported qualified, e.g., ITree::bind, ITree::trigger,
/// to avoid ambiguity with identifiers of the same name (some of which are
/// overloaded generalizations of these).
struct ITree {
  /// ITree::bind: monadic composition, tree substitution, sequencing of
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
concept Params = requires {
  typename I::ptr;
} && (requires {
  {
    I::zero()
  }
  -> std::convertible_to<typename I::ptr>;
} || requires {
  {
    I::zero
  }
  -> std::convertible_to<typename I::ptr>;
});

struct IntrinsicTableCurry {
  using ptr = crane::obj;
  enum class FailE { FAIL };
  using pure_function = crane::fn<std::optional<Sum<Nat, Nat>>(List<Nat>)>;
  template <typename ptr, typename E>
  using semantic_function =
      crane::fn<Itree<E, Sum<Nat, Nat>>(List<Nat>, std::optional<ptr>)>;
  template <typename ptr, typename E>
  using intrinsic_definitions = List<std::pair<Nat, semantic_function<ptr, E>>>;

  template <typename E>
  static Itree<E, Sum<Nat, Nat>>
  to_itree(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h,
           const std::optional<Sum<Nat, Nat>> &o) {
    if (o.has_value()) {
      const Sum<Nat, Nat> &r = *o;
      return Itree<E, Sum<Nat, Nat>>::go(
          ItreeF<E, Sum<Nat, Nat>, Itree<E, Sum<Nat, Nat>>>::retf(r));
    }
    return ITree::bind<E, Empty_set, Sum<Nat, Nat>>(
        ITree::trigger<E, Empty_set>(
            Subevent::subevent<FailE, E, Empty_set>(std::move(h), FailE::FAIL)),
        [](Empty_set) -> Itree<E, Sum<Nat, Nat>> {
          throw std::logic_error("absurd case");
        });
  }

  template <Params ParamsI, typename E>
  static semantic_function<typename ParamsI::ptr, E>
  pure_to_semantic(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h,
                   pure_function f) {
    return [=, f = std::move(f), h = std::move(h)](
        const List<Nat> &args,
        std::optional<typename ParamsI::ptr>) {
      return to_itree<E>(h, f(args));
    };
  }

  [[gnu::used]] static inline const pure_function p1 =
      [](const List<Nat> &args) -> std::optional<Sum<Nat, Nat>> {
        if (std::holds_alternative<List<Nat>::Nil>(args.v())) {
          return std::optional<Sum<Nat, Nat>>();
        } else {
          const auto &[a, l] = std::get<List<Nat>::Cons>(args.v());
          auto &&_sv = *l;
          if (std::holds_alternative<List<Nat>::Nil>(_sv.v())) {
            return std::make_optional<Sum<Nat, Nat>>(
                Sum<Nat, Nat>::inl(Nat::s(a)));
          } else {
            return std::optional<Sum<Nat, Nat>>();
          }
        }
      };
  [[gnu::used]] static inline const pure_function p2 =
      [](const List<Nat> &args) -> std::optional<Sum<Nat, Nat>> {
        if (std::holds_alternative<List<Nat>::Nil>(args.v())) {
          return std::optional<Sum<Nat, Nat>>();
        } else {
          const auto &[a, l] = std::get<List<Nat>::Cons>(args.v());
          auto &&_sv = *l;
          if (std::holds_alternative<List<Nat>::Nil>(_sv.v())) {
            return std::make_optional<Sum<Nat, Nat>>(
                Sum<Nat, Nat>::inl(a.add(a)));
          } else {
            return std::optional<Sum<Nat, Nat>>();
          }
        }
      };

  template <Params ParamsI, typename E>
  static semantic_function<typename ParamsI::ptr, E>
  my_vastart(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h) {
    return [=, h = std::move(h)](
        const List<Nat> &args,
        const std::optional<typename ParamsI::ptr> &varargs)
        -> Itree<E, Sum<Nat, Nat>> {
      if (std::holds_alternative<List<Nat>::Nil>(args.v())) {
        return to_itree<E>(h, std::optional<Sum<Nat, Nat>>());
      } else {
        const auto &[a, l] = std::get<List<Nat>::Cons>(args.v());
        auto &&_sv = *l;
        if (std::holds_alternative<List<Nat>::Nil>(_sv.v())) {
          return varargs.has_value()
              ? Itree<E, Sum<Nat, Nat>>::go(
                    ItreeF<E, Sum<Nat, Nat>, Itree<E, Sum<Nat, Nat>>>::retf(
                        Sum<Nat, Nat>::inl(a)))
              : to_itree<E>(h, std::optional<Sum<Nat, Nat>>());
        } else {
          return to_itree<E>(h, std::optional<Sum<Nat, Nat>>());
        }
      }
    };
  }

  template <Params ParamsI, typename E>
  static intrinsic_definitions<typename ParamsI::ptr, E>
  defined(ReSum<crane::obj, IFun<crane::obj, crane::obj>> h) {
    return List<
        std::pair<Nat, crane::fn<Itree<E, Sum<Nat, Nat>>(
                           List<Nat>,
                           std::optional<typename ParamsI::ptr>)>>>::cons(
        std::make_pair(Nat::s(Nat::o()), pure_to_semantic<ParamsI, E>(h, p1)),
        List<std::pair<Nat,
                       crane::fn<Itree<E, Sum<Nat, Nat>>(
                           List<Nat>,
                           std::optional<typename ParamsI::ptr>)>>>::cons(
            std::make_pair(Nat::s(Nat::s(Nat::o())),
                           pure_to_semantic<ParamsI, E>(h, p2)),
            List<std::pair<
                Nat, crane::fn<Itree<E, Sum<Nat, Nat>>(
                         List<Nat>,
                         std::optional<typename ParamsI::ptr>)>>>::cons(
                std::make_pair(Nat::s(Nat::s(Nat::s(Nat::o()))),
                               pure_to_semantic<ParamsI, E>(h, p1)),
                List<std::pair<
                    Nat, crane::fn<Itree<E, Sum<Nat, Nat>>(
                             List<Nat>,
                             std::optional<typename ParamsI::ptr>)>>>::cons(
                    std::make_pair(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))),
                                   pure_to_semantic<ParamsI, E>(h, p2)),
                    List<std::pair<
                        Nat,
                        crane::fn<Itree<E, Sum<Nat, Nat>>(
                            List<Nat>,
                            std::optional<typename ParamsI::ptr>)>>>::cons(
                        std::make_pair(
                            Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))),
                            my_vastart<ParamsI, E>(h)),
                        List<std::pair<
                            Nat, crane::fn<Itree<E, Sum<Nat, Nat>>(
                                     List<Nat>,
                                     std::optional<typename ParamsI::ptr>)>>>::cons(
                            std::make_pair(
                                Nat::s(Nat::s(
                                    Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))),
                                pure_to_semantic<ParamsI, E>(h, p1)),
                            List<
                                std::pair<
                                    Nat,
                                    crane::fn<Itree<E, Sum<Nat, Nat>>(
                                        List<Nat>,
                                        std::optional<typename ParamsI::ptr>)>>>::nil()))))));
  }

  struct natParams {
    using ptr = Nat;

    static Nat zero() { return Nat::o(); }
  };

  static_assert(Params<natParams>);
  static inline const Nat count =
      defined<natParams, FailE>(
          CategoryOps::ReSum_id<crane::obj, crane::fn<crane::obj(crane::obj)>>(
              [](crane::obj) {
                return crane_erase_global<Function::Id_IFun, crane::obj>();
              },
              crane::obj()))
          .length();
  static inline const bool is_six =
      count.eqb(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))));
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
