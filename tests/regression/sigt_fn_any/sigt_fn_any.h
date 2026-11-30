#pragma once
/// @file

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <functional>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename A> struct List;
template <typename A, typename P> struct SigT;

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
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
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

  template <typename CraneU0, typename CraneU1>
  operator SigT<CraneU0, CraneU1>() const {
    return {[&]() -> CraneU0 {
              if constexpr (crane_convertible<CraneU0, const A &>) {
                return crane_convert<CraneU0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> CraneU1 {
              if constexpr (crane_convertible<CraneU1, const P &>) {
                return crane_convert<CraneU1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }
};

/// Abstract semantic-type family, mirroring parse-a-lot's `nt_semty`.
template <typename M>
concept SEM = requires {
  typename M::idx;
  typename M::sem;
};

template <SEM S> struct Make {
  /// `production`-analog: an index plus a list of indices.
  using prod2 = std::pair<typename S::idx, List<typename S::idx>>;
  /// `predicate_semty`-analog: a value-dependent function type. The
  /// `let (a, _) := p` blocks reduction for a variable `p`, so Crane must erase
  /// `pred_ty p` to `std::any` — exactly like `predicate_semty` in Defs.v.
  using pred_ty = crane::obj;
  /// `grammar_entry`-analog: a dependent pair carrying the function payload.
  using entry = SigT<prod2, pred_ty>;

  /// Build an entry from a concrete index and a predicate lambda.
  /// The lambda is stored at the erased type `pred_ty (a, [])` = `std::any`.
  template <typename F1> static entry mk(typename S::idx a, F1 &&f) {
    return SigT<prod2, crane::obj>::existt(
        std::make_pair(std::move(a), List<typename S::idx>::nil()),
        crane_erase_fn(f));
  }

  /// Look up + apply: destructure the entry and apply the stored predicate.
  /// Here the projected `f` has C++ static type `std::any`, so Crane emits
  /// <tt>any_cast\<std::function\<\.\.\.\>\>(f)(\.\.\.)</tt> — the failing
  /// cast.
  template <typename F1>
  static bool run(const SigT<std::pair<typename S::idx, List<typename S::idx>>,
                             crane::obj> &e,
                  F1 &&arg) {
    const auto &[x0, a1] = e;
    const auto &[a, _] = x0;
    if (crane::any_cast<bool>(
            crane::any_cast<crane::fn<crane::obj(crane::obj)>>(a1)(
                crane_call_erased(arg, a)))) {
      return true;
    }
    return false;
  }
};

struct Inst {
  using idx = std::monostate;
  using sem = uint64_t;
};

using M = Make<Inst>;
[[gnu::used]] inline const M::entry my_entry = M::mk(
    std::monostate{}, crane_erase_fn<bool>([](uint64_t n) { return n == 0; }));
Inst::sem my_arg(std::monostate _x);
/// In Rocq this evaluates to `true` ((fun n =\> n =? 0) 0), and the extracted
/// C++ now returns `true` as well.  Kept as a function (not a value) so the C++
/// test driver can invoke it under try/catch (before the fix it threw
/// `std::bad_any_cast`).
bool check();
