#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }

  /// An alternative tail-recursive definition for reverse
  List<A> rev_append(List<A> l_) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    List<A> cur_l_ = std::move(l_);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_l_;
      } else {
        const auto &[a, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_l_ = List<A>::cons(a, std::move(cur_l_));
      }
    }
  }
};

struct Monad0 {
  template <Monad MonadI, typename T>
  static typename MonadI::template m<T> ret(const T &x);
  template <Monad MonadI, typename T, typename U, typename F1>
  static typename MonadI::template m<U> bind(typename MonadI::template m<T> x,
                                             F1 &&x0);
};

/// `map_monad_acc` (Vellvm's `ListUtil.map_monad_acc`) is a local `fix` whose
/// recursive call sits in a `bind` continuation. Crane emitted the fix as
/// <tt>auto loop_impl = [\&](auto \&_self_loop, \.\.\.) { \.\.\. f(a0) \.\.\. }</tt>
/// and the continuation as `[=](T3 b) { return _self_loop(_self_loop, ...); }`,
/// which copied `loop_impl` -- still holding `f` and the enclosing frame {e by
/// reference} -- into a closure that escapes. In a state monad the bind does
/// not run the continuation; it returns a function of the state, which is
/// called after `map_monad_acc` has returned, by when `f` is a dangling
/// reference. The fixpoint's escape analysis looked only at the code after the
/// fixpoint, never inside its own bodies, and not at all when the fixpoint is
/// applied where it is defined. A self-call inside a closure the fixpoint's
/// body builds now makes the fixpoint capture by value.
///
/// `check` alone can pass, because the dead frame is often still intact; the
/// test driver also builds the state function, overwrites the stack, and only
/// then runs it.
///
/// Found in Vellvm's mem-scan and alloca-churn (`Memory1`'s state monad
/// `memS`).
struct LocalFixEscapesByRef {
  /// A record, like Vellvm's `MemS`: `bind` builds a new state function and
  /// returns it without running `k`.
  template <typename A> struct res {
    // DATA
    uint64_t s;
    A a;

    // ACCESSORS
    res<A> clone() const { return {s, a}; }

    template <typename CraneU> operator res<CraneU>() const {
      return {s, [&]() -> CraneU {
        if constexpr (crane_convertible<CraneU, const A &>) {
          return crane_convert<CraneU>(a);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }

    // CREATORS
    static res<A> res0(uint64_t s, A a) { return {s, std::move(a)}; }
  };

  template <typename A, typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &, const A &>
  static P res_rect(F0 &&f, const res<A> &r) {
    const auto &[s, a] = r;
    return f(s, a);
  }

  template <typename A, typename P, typename F0>
  static P res_rec(F0 &&f, const res<A> &r) {
    return res_rect<A, P>(f, r);
  }

  template <typename A> struct st {
    crane::fn<res<A>(uint64_t)> runst;

    // ACCESSORS
    template <typename CraneU> operator st<CraneU>() const {
      return {crane_convert<crane::fn<res<CraneU>(uint64_t)>>(runst)};
    }
  };

  struct Monad_st {
    template <typename CraneA0> using m = st<CraneA0>;

    template <typename CraneA0> static st<CraneA0> ret(CraneA0 x) {
      return st<CraneA0>{[=, x = std::move(x)](uint64_t s) {
        return res<crane::obj>::res0(s, x);
      }};
    }

    template <typename CraneA0, typename CraneA1>
    static st<CraneA1> bind(st<CraneA0> m, crane::fn<st<CraneA1>(CraneA0)> k) {
      return st<CraneA1>{[=, k = std::move(k), m = std::move(m)](uint64_t s) {
        const auto &_sv = m.runst(s);
        const auto &[s_, a] = _sv;
        return k(a).runst(s_);
      }};
    }
  };

  static_assert(Monad<Monad_st>);

  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<st<B>, const F0 &, A &&>
  static st<List<B>> map_monad_acc(F0 &&f, const List<A> &l) {
    auto loop_impl =
        [=](auto &_self_loop, List<B> acc, List<A> l0) -> st<List<B>> {
          if (std::holds_alternative<typename List<A>::Nil>(l0.v_mut())) {
            return Monad_st::template ret<List<B>>(
                acc.rev_append(List<B>::nil()));
          } else {
            auto &[a, l_] = std::get<typename List<A>::Cons>(l0.v_mut());
            const List<A> &l_value_ = *l_;
            return Monad_st::template bind<B, List<B>>(
                f(std::move(a)),
                [=, l_value_ = l_value_, acc = std::move(acc)](const B &b) {
                  return _self_loop(_self_loop, List<B>::cons(b, acc),
                                    l_value_);
                });
          }
        };
    List<B> acc0 = List<B>::nil();
    List<A> l1 = l;
    return loop_impl(loop_impl, std::move(acc0), std::move(l1));
  }

  /// Each step doubles the element and counts one state tick.
  static res<List<uint64_t>> run(const List<uint64_t> &l);
  static bool check();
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
