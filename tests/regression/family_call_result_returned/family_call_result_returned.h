#pragma once
/// @file
/// A call whose declared result type is a type family,
/// `get : forall t, nat -> den t`, returns a `crane::obj` in C++; used at a
/// concrete type it is recovered at that type: returned from a function of type
/// `nat` (`f`) or `bool` (`b`), bound by a `let` at `nat` (`squared`), and
/// stored in a list of `nat` (`listed`). The same holds for a result typed by a
/// record's carrier, `car M`, at a known record (`carried`). Next to
/// `den_fn_result_not_cast`, which calls a function-typed value. Expected:
/// `t_f = 4`, `t_b = 1`, `t_squared = 16`, `t_listed = 4`, `t_carried = 5`.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct Nat {
  static bool even(uint64_t n);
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

  /// Head and tail.
  A hd(A default_) const {
    if (std::holds_alternative<Nil>(this->v())) {
      return default_;
    }
    const auto &[x, _] = std::get<Cons>(this->v());
    return x;
  }
};

struct FamilyCallResultReturned {
  enum class Ty { TN, TB };

  template <typename P> static P ty_rect(P tN, P tB, Ty t) {
    switch (t) {
    case Ty::TN: {
      return tN;
    }
    case Ty::TB: {
      return tB;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P ty_rec(P tN, P tB, Ty t) {
    return ty_rect<P>(std::move(tN), std::move(tB), t);
  }

  using den = crane::obj;
  static den get(Ty t, uint64_t n);
  static uint64_t f(uint64_t n);
  static bool b(uint64_t n);
  static uint64_t squared(uint64_t n);
  static List<uint64_t> listed(uint64_t n);

  struct pointed {
    crane::obj point;
  };

  using car = crane::obj;
  [[gnu::used]] static inline const pointed nat_pointed = pointed{UINT64_C(5)};
  static car point_of(const pointed &m);
  static uint64_t carried(uint64_t _x);
  static inline const uint64_t t_f = f(4);
  static inline const uint64_t t_b = (b(4) ? UINT64_C(1) : UINT64_C(0));
  static inline const uint64_t t_squared = squared(4);
  static inline const uint64_t t_listed = listed(4).hd(UINT64_C(0));
  static inline const uint64_t t_carried = carried(4);
};
