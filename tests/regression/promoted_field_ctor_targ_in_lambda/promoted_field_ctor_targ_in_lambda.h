#pragma once
/// @file
/// Crane bug: a constructor whose type argument is a section-local instance's
/// `Type` field, built inside a lambda, spells the instance at `std::any`
/// instead of the declaration's own `_tcI0`: MemS\<typename
/// MemoryModelStateV\<std::any\>::state, ...\>::mub(msg)
/// (<tt>constraints not satisfied \.\.\. with _tcI0 = std::any</tt>).
///
/// Reduced from Vellvm, `Semantics/Implementations/Memory.v` `read_byte_raw`:
/// <tt>s \<- get ;; match \.\.\. with Some b =\> ret b | None =\> Mub msg end</tt>,
/// where `memM := memS state ptr provenance`.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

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
template <typename I>
concept MemState = requires {
  typename I::state;
  { I::size_of(std::declval<typename I::state>()) } -> std::convertible_to<Nat>;
} && (requires {
  {
    I::initial_state()
  }
  -> std::convertible_to<typename I::state>;
} || requires {
  {
    I::initial_state
  }
  -> std::convertible_to<typename I::state>;
});

struct PromotedFieldCtorTargInLambda {
  using ptr = crane::obj;
  using state = crane::obj;

  template <typename S, typename X> struct memS {
    // TYPES
    struct Mret {
      X a0;
    };

    struct Mub {
      Nat a0;
    };

    struct Mget {
      crane::fn<memS<S, X>(S)> a0;
    };

    using variant_t = std::variant<Mret, Mub, Mget>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    memS() {}

    explicit memS(Mret _v) : v_(std::move(_v)) {}

    explicit memS(Mub _v) : v_(std::move(_v)) {}

    explicit memS(Mget _v) : v_(std::move(_v)) {}

    template <typename CraneU0, typename CraneU1>
    memS(const memS<CraneU0, CraneU1> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename memS<CraneU0, CraneU1>::Mret>(
                    _other.v())) {
              const auto &[a0] =
                  std::get<typename memS<CraneU0, CraneU1>::Mret>(_other.v());
              return Mret{[&]() -> X {
                if constexpr (crane_convertible<X, const CraneU1 &>) {
                  return crane_convert<X>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else if (
                std::holds_alternative<typename memS<CraneU0, CraneU1>::Mub>(
                    _other.v())) {
              const auto &[a0] =
                  std::get<typename memS<CraneU0, CraneU1>::Mub>(_other.v());
              return Mub{a0};
            } else {
              const auto &[a0] =
                  std::get<typename memS<CraneU0, CraneU1>::Mget>(_other.v());
              return Mget{crane_convert<crane::fn<memS<S, X>(S)>>(a0)};
            }
          }()) {}

    static memS<S, X> mret(X a0) { return memS<S, X>(Mret{std::move(a0)}); }

    static memS<S, X> mub(Nat a0) { return memS<S, X>(Mub{std::move(a0)}); }

    static memS<S, X> mget(crane::fn<memS<S, X>(S)> a0) {
      return memS<S, X>(Mget{std::move(a0)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename S, typename X, typename P>
  static P memS_rect(const std::type_identity_t<crane::fn<P(X)>> &f,
                     const std::type_identity_t<crane::fn<P(Nat)>> &f0,
                     const std::type_identity_t<crane::fn<
                         P(crane::fn<memS<S, X>(S)>, crane::fn<P(S)>)>> &f1,
                     const memS<S, X> &m) {
    if (std::holds_alternative<typename memS<S, X>::Mret>(m.v())) {
      const auto &[y] = std::get<typename memS<S, X>::Mret>(m.v());
      return f(y);
    } else if (std::holds_alternative<typename memS<S, X>::Mub>(m.v())) {
      const auto &[n] = std::get<typename memS<S, X>::Mub>(m.v());
      return f0(n);
    } else {
      const auto &[m0] = std::get<typename memS<S, X>::Mget>(m.v());
      return f1(m0, [=, f = f, f0 = f0, f1 = f1, m0 = m0](const S &y) {
        return memS_rect<S, X, P>(f, f0, f1, m0(y));
      });
    }
  }

  template <typename S, typename X, typename P, typename F0, typename F1,
            typename F2>
  static P memS_rec(F0 &&f, F1 &&f0, F2 &&f1, const memS<S, X> &m) {
    return memS_rect<S, X, P>(f, f0, f1, m);
  }

  template <typename S, typename X, typename Y>
  static memS<S, Y>
  memS_bind(const memS<S, X> &c,
            std::type_identity_t<crane::fn<memS<S, Y>(X)>> k) {
    if (std::holds_alternative<typename memS<S, X>::Mret>(c.v())) {
      const auto &[x] = std::get<typename memS<S, X>::Mret>(c.v());
      return k(x);
    } else if (std::holds_alternative<typename memS<S, X>::Mub>(c.v())) {
      const auto &[n] = std::get<typename memS<S, X>::Mub>(c.v());
      return memS<S, Y>::mub(n);
    } else {
      const auto &[g] = std::get<typename memS<S, X>::Mget>(c.v());
      return memS<S, Y>::mget([=, g = g, k = std::move(k)](const S &s) {
        return memS_bind<S, X, Y>(g(s), k);
      });
    }
  }

  template <typename T1> struct memS_mon {
    template <typename CraneA0> using m = memS<T1, CraneA0>;

    template <typename CraneA0> static memS<T1, CraneA0> ret(CraneA0 x) {
      return memS<T1, CraneA0>::mret(std::move(x));
    }

    template <typename CraneA0, typename CraneA1>
    static memS<T1, CraneA1> bind(memS<T1, CraneA0> a0,
                                  crane::fn<memS<T1, CraneA1>(CraneA0)> a1) {
      return memS_bind<T1, CraneA0, CraneA1>(a0, std::move(a1));
    }
  };

  template <typename T1> static const memS<T1, T1> &get() {
    static const memS<T1, T1> v =
        memS<T1, T1>::mget([](const auto &s) { return memS<T1, T1>::mret(s); });
    return v;
  }

  template <typename state, typename A> using memM = memS<state, A>;

  template <typename ptr> struct St {
    List<ptr> mem;
  };

  template <Params ParamsI> struct StateV {
    using ptr = typename ParamsI::ptr;
    using state = St<typename ParamsI::ptr>;

    static St<typename ParamsI::ptr> initial_state() {
      return St<typename ParamsI::ptr>{List<typename ParamsI::ptr>::nil()};
    }

    static Nat size_of(St<typename ParamsI::ptr> s) {
      return std::move(s).mem.length();
    }
  };

  template <Params ParamsI>
  static memM<typename StateV<ParamsI>::state, Nat> read_size(const Nat &msg) {
    return memS_mon<St<typename ParamsI::ptr>>::template bind<
        St<typename ParamsI::ptr>, Nat>(
        get<St<typename ParamsI::ptr>>(),
        [=, msg = msg](const St<typename ParamsI::ptr> &s)
            -> memS<typename StateV<ParamsI>::state, Nat> {
          auto &&_sv = StateV<ParamsI>::size_of(s);
          if (std::holds_alternative<Nat::O>(_sv.v())) {
            return memS<typename StateV<ParamsI>::state, Nat>::mub(msg);
          } else {
            const auto &[k] = std::get<Nat::S>(_sv.v());
            return memS_mon<St<typename ParamsI::ptr>>::template ret<Nat>(*k);
          }
        });
  }

  template <Params ParamsI>
  static std::optional<Nat> run(const memS<St<typename ParamsI::ptr>, Nat> &m,
                                const St<typename ParamsI::ptr> &s) {
    if (std::holds_alternative<
            typename memS<St<typename ParamsI::ptr>, Nat>::Mret>(m.v())) {
      const auto &[x] =
          std::get<typename memS<St<typename ParamsI::ptr>, Nat>::Mret>(m.v());
      return std::make_optional<Nat>(x);
    } else if (std::holds_alternative<
                   typename memS<St<typename ParamsI::ptr>, Nat>::Mub>(m.v())) {
      return std::optional<Nat>();
    } else {
      const auto &[k] =
          std::get<typename memS<St<typename ParamsI::ptr>, Nat>::Mget>(m.v());
      auto &&_sv0 = k(s);
      if (std::holds_alternative<
              typename memS<St<typename ParamsI::ptr>, Nat>::Mret>(_sv0.v())) {
        const auto &[x] =
            std::get<typename memS<St<typename ParamsI::ptr>, Nat>::Mret>(
                _sv0.v());
        return std::make_optional<Nat>(x);
      } else {
        return std::optional<Nat>();
      }
    }
  }

  struct natParams {
    using ptr = Nat;

    static Nat zero() { return Nat::o(); }
  };

  static_assert(Params<natParams>);
  static inline const bool is_zero = []() -> bool {
    auto _cs = run<natParams>(
        read_size<natParams>(Nat::s(Nat::s(Nat::s(Nat::o())))),
        St<Nat>{List<Nat>::cons(Nat::s(Nat::o()), List<Nat>::nil())});
    if (_cs.has_value()) {
      const Nat &n = *_cs;
      return n.eqb(Nat::o());
    } else {
      return false;
    }
  }();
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
