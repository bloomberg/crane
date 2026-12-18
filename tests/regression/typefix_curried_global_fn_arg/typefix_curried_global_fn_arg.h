#pragma once
/// @file
/// From qedb's verified SQL parser (Parser/Expressions.v's
/// `rule NAtTail [] id_expr` read by
/// `rule (NAtom h) [..; nt NAtTail] (fun e f => f e)`): as
/// tests/regression/typefix_curried_fn_arg, an action of type
/// `curried [Y] (value X)` takes a child's value of function type
/// (`value Y = nat -> nat`, `fun g => g 4`), but here the child's value is a
/// global function (`rule Y [] succ1`) rather than a lambda. Passed at the
/// boxed `curried [] (value Y)` through a coercion to an opaque type, the
/// global is erased as the lambda is (`crane_erase_global<succ1>`), so the
/// action reads it back at `nat -> nat`. Expected: `test` is 5.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <functional>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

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
};

/// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
/// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
template <typename A, typename P> struct SigT {
  // DATA
  A x;
  P a1;

  // ACCESSORS
  SigT<A, P> clone() const { return {x, a1}; }

  template <typename U0, typename U1>
    requires crane_convertible<U0, const A &> &&
             crane_convertible<U1, const P &>
  operator SigT<U0, U1>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const A &>) {
                return crane_convert<U0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const P &>) {
                return crane_convert<U1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }

  P projT2() const {
    const auto &[_, h] = *this;
    return h;
  }
};

struct TypefixCurriedGlobalFnArg {
  enum class Nt { X, Y };

  template <typename P> static P nt_rect(P x, P y, Nt n) {
    switch (n) {
    case Nt::X: {
      return x;
    }
    case Nt::Y: {
      return y;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P nt_rec(P x, P y, Nt n) {
    return nt_rect<P>(std::move(x), std::move(y), n);
  }

  using value = crane::obj;

  struct sem {
    // DATA
    value v_0;

    // ACCESSORS
    sem clone() const { return {v_0}; }

    // CREATORS
    static sem sem0(value v_0) { return {std::move(v_0)}; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const value &>
  static P sem_rect(Nt, F &&sem0, const sem &s) {
    const auto &[v] = s;
    return sem0(v);
  }

  template <typename P, typename F>
  static P sem_rec(Nt _x, F &&sem0, const sem &s) {
    return sem_rect<P>(_x, sem0, s);
  }

  static value unsem(Nt _x, const sem &s);
  using vals = crane::obj;
  template <typename R = void> using curried = crane::obj;

  template <typename R>
  static R uncurry(const List<Nt> &ys, curried<R> r, vals x) {
    if (std::holds_alternative<List<Nt>::Nil>(ys.v())) {
      return crane_any_cast<R>(std::move(r));
    }
    const auto &[y, ys_] = std::get<List<Nt>::Cons>(ys.v());
    return uncurry<R>(
        *ys_,
        crane::any_cast<crane::fn<crane::obj(crane::obj)>>(std::move(r))(
            unsem(y, crane::any_cast<sem>(
                         crane::any_cast<std::pair<crane::obj, crane::obj>>(x)
                             .first))),
        crane::any_cast<std::pair<crane::obj, crane::obj>>(x).second);
  }

  using entry = SigT<std::pair<Nt, List<Nt>>, crane::fn<sem(vals)>>;
  static entry rule(Nt x, List<Nt> ys, curried<value> f);
  static sem run(const entry &p, vals x);
  static uint64_t succ1(uint64_t n);
  static inline const entry ey =
      rule(Nt::Y, List<Nt>::nil(), crane_erase_global<succ1>());
  static inline const entry ex =
      rule(Nt::X, List<Nt>::cons(Nt::Y, List<Nt>::nil()),
           crane_erase_fn([](const crane::fn<uint64_t(uint64_t)> &g) {
             return g(UINT64_C(4));
           }));
  static inline const uint64_t test = crane::any_cast<uint64_t>([]() {
    const auto &_sv =
        run(ex, std::make_pair(crane::obj(run(ey, std::monostate{})),
                               crane::obj(std::monostate{})));
    const auto &[v] = _sv;
    return crane::any_cast<uint64_t>(v);
  }());
};
