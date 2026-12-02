#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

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

struct UniversePoly {
  template <typename A> static A poly_id(A x) { return x; }

  static inline const uint64_t test_id_nat = poly_id<uint64_t>(UINT64_C(42));
  static inline const bool test_id_bool = poly_id<bool>(true);

  template <typename A, typename B> struct ppair {
    A pfst;
    B psnd;
  };

  static inline const ppair<uint64_t, bool> test_pair =
      ppair<uint64_t, bool>{UINT64_C(5), true};
  static inline const uint64_t test_pfst = test_pair.pfst;
  static inline const bool test_psnd = test_pair.psnd;

  template <typename A> struct poption {
    // TYPES
    struct Pnone {};

    struct Psome {
      A a0;
    };

    using variant_t = std::variant<Pnone, Psome>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    poption() {}

    explicit poption(Pnone _v) : v_(_v) {}

    explicit poption(Psome _v) : v_(std::move(_v)) {}

    static poption<A> pnone() { return poption<A>(Pnone{}); }

    static poption<A> psome(A a0) { return poption<A>(Psome{std::move(a0)}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F1>
    requires std::is_invocable_r_v<P, F1 &, const A &>
  static P poption_rect(P f, F1 &&f0, const poption<A> &p) {
    if (std::holds_alternative<typename poption<A>::Pnone>(p.v())) {
      return f;
    } else {
      const auto &[a] = std::get<typename poption<A>::Psome>(p.v());
      return f0(a);
    }
  }

  template <typename A, typename P, typename F1>
  static P poption_rec(P f, F1 &&f0, const poption<A> &p) {
    return poption_rect<A, P>(std::move(f), f0, p);
  }

  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<B, F0 &, const A &>
  static poption<B> poption_map(F0 &&f, const poption<A> &o) {
    if (std::holds_alternative<typename poption<A>::Pnone>(o.v())) {
      return poption<B>::pnone();
    } else {
      const auto &[x] = std::get<typename poption<A>::Psome>(o.v());
      return poption<B>::psome(f(x));
    }
  }

  template <typename A, typename B, typename F1>
    requires std::is_invocable_r_v<poption<B>, F1 &, const A &>
  static poption<B> poption_bind(const poption<A> &o, F1 &&f) {
    if (std::holds_alternative<typename poption<A>::Pnone>(o.v())) {
      return poption<B>::pnone();
    } else {
      const auto &[x] = std::get<typename poption<A>::Psome>(o.v());
      return f(x);
    }
  }

  static inline const poption<uint64_t> test_map_some =
      poption_map<uint64_t, uint64_t>(
          [](uint64_t n) { return n + 1; },
          poption<uint64_t>::psome(UINT64_C(5)));
  static inline const poption<uint64_t> test_map_none =
      poption_map<uint64_t, uint64_t>(
          [](uint64_t n) { return n + 1; },
          poption<uint64_t>::pnone());
  static inline const poption<uint64_t> test_bind =
      poption_bind<uint64_t, uint64_t>(
          poption<uint64_t>::psome(UINT64_C(3)),
          [](uint64_t n) { return poption<uint64_t>::psome(n + n); });

  template <typename A> static uint64_t poly_length(const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return 0;
    } else {
      const auto &[_, rest] = std::get<typename List<A>::Cons>(l.v());
      return poly_length<A>(*rest) + 1;
    }
  }

  static inline const uint64_t test_length =
      poly_length<uint64_t>(List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(
              UINT64_C(2),
              List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil()))));
};
