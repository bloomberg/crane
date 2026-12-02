#pragma once
/// @file
/// Crane bug: a use of an instance parametric over a family (fixed as a
/// `template <typename T1> struct Monad_box` in 0b2cfbbd5) names the instance
/// without its family argument.
///
/// Observed: template \<typename T1\> static box\<AllE\<T1, std::any\>, Nat\>
/// incr(const Nat \&n) { return bind\<Monad_box, Nat, Nat\>(ret\<Monad_box,
/// Nat\>(n), [](Nat m) { return ret\<Monad_box, Nat\>(Nat::s(m)); }); It should
/// be `Monad_box<AllE<T1, std::any>>`. Diagnostic: error: no matching function
/// for call to 'ret' (Vellvm: "candidate template ignored: invalid
/// explicitly-specified argument for template parameter '_tcI0'")
///
/// The family here is an alias over a section variable (`AllE` under
/// `Context {P : Type}`), as in Vellvm, where the events are
/// `CFGEtop := CallE +' ...` inside the `Params` section and code runs in
/// `CFGtop := itree CFGEtop`. (instance_family_param's use at a closed family,
/// `box noE`, passes.)
///
/// Reduced from Vellvm, `Semantics/Libraries.v` (`i8_str_index`'s `ITree.iter`
/// body `ret (inl ...)`), emitted as `Monad0::template ret<Monad_itree, ...>`
/// (30 errors).

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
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

template <typename I>
concept Monad = requires {
  typename I::template M<crane::obj>;
  {
    I::template ret<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
  {
    I::template bind<crane::obj, crane::obj>(
        std::declval<typename I::template M<crane::obj>>(),
        std::declval<crane::fn<typename I::template M<crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
};

struct InstanceUseDropsFamilyArg {
  template <Monad MonadI, typename A>
  static typename MonadI::template M<A> ret(const A &x) {
    return MonadI::template ret<A>(x);
  }

  template <Monad MonadI, typename A, typename B, typename F1>
  static typename MonadI::template M<B> bind(typename MonadI::template M<A> x,
                                             F1 &&x0) {
    return MonadI::template bind<A, B>(std::move(x), x0);
  }

  template <typename E, typename A> struct box {
    // DATA
    A a;

    // ACCESSORS
    box<E, A> clone() const { return {a}; }

    template <typename CraneU0, typename CraneU1>
    operator box<CraneU0, CraneU1>() const {
      return {[&]() -> CraneU1 {
        if constexpr (crane_convertible<CraneU1, const A &>) {
          return crane_convert<CraneU1>(a);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }

    // CREATORS
    static box<E, A> box0(A a) { return {std::move(a)}; }
  };

  template <typename E, typename A, typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const A &>
  static P box_rect(F0 &&f, const box<E, A> &b) {
    const auto &[a] = b;
    return f(a);
  }

  template <typename E, typename A, typename P, typename F0>
  static P box_rec(F0 &&f, const box<E, A> &b) {
    return box_rect<E, A, P>(f, b);
  }

  template <typename T1> struct Monad_box {
    template <typename CraneA0> using M = box<T1, CraneA0>;

    template <typename CraneA0> static box<T1, CraneA0> ret(CraneA0 a) {
      return box<T1, CraneA0>::box0(std::move(a));
    }

    template <typename CraneA0, typename CraneA1>
    static box<T1, CraneA1> bind(box<T1, CraneA0> m,
                                 crane::fn<box<T1, CraneA1>(CraneA0)> k) {
      auto &[a] = m;
      return k(std::move(a));
    }
  };

  template <typename P> struct aE {
    // DATA
    P a0;

    // ACCESSORS
    aE<P> clone() const { return {a0}; }

    template <typename CraneU> operator aE<CraneU>() const {
      return {[&]() -> CraneU {
        if constexpr (crane_convertible<CraneU, const P &>) {
          return crane_convert<CraneU>(a0);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }

    // CREATORS
    static aE<P> a(P a0) { return {std::move(a0)}; }
  };

  enum class BE { B };
  template <typename P, typename X = void> using AllE = Sum<aE<P>, BE>;
  template <typename P, typename X> using top = box<AllE<P, crane::obj>, X>;

  template <typename P>
  static box<AllE<P, crane::obj>, Nat> incr(const Nat &n) {
    return Monad_box<AllE<P, crane::obj>>::template bind<Nat, Nat>(
        Monad_box<AllE<P, crane::obj>>::template ret<Nat>(n), [](const Nat &m) {
          return Monad_box<AllE<P, crane::obj>>::template ret<Nat>(Nat::s(m));
        });
  }

  static inline const box<AllE<Nat, crane::obj>, Nat> r =
      incr<Nat>(Nat::s(Nat::s(Nat::o())));
  static inline const bool is_three = []() {
    const auto &_sv = r;
    const auto &[n] = _sv;
    return n.eqb(Nat::s(Nat::s(Nat::s(Nat::o()))));
  }();
};
