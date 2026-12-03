#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <type_traits>
#include <utility>
#include <variant>

template <typename M>
concept Monoid = requires {
  typename M::T;
  requires (requires {
    {
      M::empty
    }
    -> std::convertible_to<typename M::T>;
  } || requires {
    {
      M::empty()
    }
    -> std::convertible_to<typename M::T>;
  });
  {
    M::append(std::declval<typename M::T>(), std::declval<typename M::T>())
  } -> std::same_as<typename M::T>;
};

struct TypeApp {
  template <typename A> static A id(A x) { return x; }

  static inline const uint64_t id_int = id<uint64_t>(42);
  static inline const bool id_bool = id<bool>(true);

  template <typename A, typename B, typename C, typename F, typename G>
    requires std::is_invocable_r_v<C, F &, B> &&
             std::is_invocable_r_v<B, G &, const A &>
  static C compose(F &&g, G &&f, const A &x) {
    return g(f(x));
  }

  template <typename A> static A nested_poly(A x) {
    return id<A>(id<A>(id<A>(std::move(x))));
  }

  template <typename A> struct list {
    // TYPES
    struct Nil {};

    struct Cons {
      A a0;
      std::shared_ptr<list<A>> a1;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    list() {}

    explicit list(Nil _v) : v_(_v) {}

    explicit list(Cons _v) : v_(std::move(_v)) {}

    static list<A> nil() { return list<A>(Nil{}); }

    static list<A> cons(A a0, crane::shared_child_slot<list<A>> a1) {
      return list<A>(Cons{std::move(a0), a1.take()});
    }

    static list<A> of(std::initializer_list<A> xs) {
      list<A> l = list<A>::nil();
      for (auto &x : std::views::reverse(xs)) {
        l = list<A>::cons(x, std::move(l));
      }
      return l;
    }

    // MANIPULATORS
    ~list() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<list<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<list<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    list(const list &) = default;
    list &operator=(const list &) = default;
    list(list &&) = default;
    list &operator=(list &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F>
  static P list_rect(P nil0, F &&cons0, const list<A> &l) {
    if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
      return nil0;
    }
    const auto &[a, l0] = std::get<typename list<A>::Cons>(l.v());
    return cons0(a, *l0, list_rect<A, P>(std::move(nil0), cons0, *l0));
  }

  template <typename A, typename P, typename F>
  static P list_rec(P nil0, F &&cons0, const list<A> &l) {
    return list_rect<A, P>(std::move(nil0), cons0, l);
  }

  template <typename A, typename B, typename F>
    requires std::is_invocable_r_v<B, F &, const A &>
  static list<B> map(F &&f, const list<A> &l) {
    if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
      return list<B>::nil();
    }
    const auto &[x, xs] = std::get<typename list<A>::Cons>(l.v());
    return list<B>::cons(f(x), map<A, B>(f, *xs));
  }

  static inline const list<uint64_t> test_map = map<uint64_t, uint64_t>(
      [](uint64_t x) { return x + 1; },
      list<uint64_t>::of({1, 2, 3}));
  static list<uint64_t> map_succ(const list<uint64_t> &l);
  static inline const list<uint64_t> test_map_succ = map_succ(
      list<uint64_t>::cons(5, list<uint64_t>::cons(6, list<uint64_t>::nil())));

  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A> &&
             std::is_invocable_r_v<A, F &, const A &>
  static A twice(F &&f, const A &x) {
    return f(f(x));
  }

  static inline const uint64_t test_twice =
      twice<uint64_t>([](uint64_t x) { return x + 1; }, 10);

  struct NatMonoid {
    using T = uint64_t;
    static constexpr uint64_t empty = 0;
    static uint64_t append(uint64_t n, uint64_t m);
  };

  template <Monoid M> struct UseMonoid {
    static const typename M::T &combine_empty() {
      static const typename M::T v = M::append(M::empty, M::empty);
      return v;
    }

    static typename M::T triple(typename M::T x) {
      return M::append(x, M::append(x, x));
    }
  };

  using NatMonoidUser = UseMonoid<NatMonoid>;
  static inline const NatMonoid::T monoid_test = NatMonoidUser::combine_empty();
};
