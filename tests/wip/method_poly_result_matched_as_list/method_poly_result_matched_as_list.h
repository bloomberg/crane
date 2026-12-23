#pragma once
/// @file
/// Crane bug: the program compiles, then ends in an uncaught
/// `std::bad_any_cast`. No flag is needed. `choose` is polymorphic and becomes
/// a member function of `e`; at `list nat` it returns a `List<uint64_t>`. A
/// `match` on the call casts it from a box it is not in:
/// List\<uint64_t\>(crane::any_cast\<List\<crane::obj\>\>( x.template
/// choose\<List\<uint64_t\>\>(l, ..))) Bound by the callee as an argument
/// (`List.length (choose ..)`), or at `option nat` or a pair, the call is not
/// cast and is right. The type `d` must come first: without it `choose` is a
/// function outside `e`, and the match is right. Found by cranefuzz round 55
/// (FZ_ADT). Expected: runs; `t_first = 1`, `t_in_function = 7`,
/// `t_length = 2`.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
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

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

struct MethodPolyResultMatchedAsList {
  struct d {
    // DATA
    uint64_t a0;

    // ACCESSORS
    d clone() const { return {a0}; }

    // CREATORS
    static d k0(uint64_t a0) { return {a0}; }

    template <typename P, typename F> P d_rec(F &&k0) const {
      return this->template d_rect<P>(k0);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P d_rect(F &&k0) const {
      const auto &[n] = *this;
      return k0(n);
    }
  };

  struct e {
    // TYPES
    struct E0 {};

    struct F {
      uint64_t a0;
    };

    using variant_t = std::variant<E0, F>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    e() {}

    explicit e(E0 _v) : v_(_v) {}

    explicit e(F _v) : v_(std::move(_v)) {}

    static e e0() { return e(E0{}); }

    static e f(uint64_t a0) { return e(F{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t first(List<uint64_t> l) const {
      auto &&_sv = List<uint64_t>(crane::any_cast<List<crane::obj>>(
          this->template choose<List<uint64_t>>(
              std::move(l), List<uint64_t>::cons(3, List<uint64_t>::nil()))));
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
        return 0;
      } else {
        const auto &[n, _] = std::get<List<uint64_t>::Cons>(_sv.v());
        return n;
      }
    }

    template <typename A> A choose(A a, A b) const {
      if (std::holds_alternative<E0>(this->v())) {
        return a;
      }
      return b;
    }

    template <typename P, typename G> P e_rec(P e0, G &&f) const {
      return this->template e_rect<P>(std::move(e0), f);
    }

    template <typename P, typename G>
      requires std::is_invocable_r_v<P, G &, const uint64_t &>
    P e_rect(P e0, G &&f) const {
      if (std::holds_alternative<E0>(this->v())) {
        return e0;
      }
      const auto &[n] = std::get<F>(this->v());
      return f(n);
    }
  };

  static inline const uint64_t t_length =
      e::e0().template choose<List<uint64_t>>(
          List<uint64_t>::cons(1,
                               List<uint64_t>::cons(2, List<uint64_t>::nil())),
          List<uint64_t>::cons(3, List<uint64_t>::nil()))
          .length();
  static inline const uint64_t t_first = []() {
    auto &&_sv = List<uint64_t>(crane::any_cast<List<crane::obj>>(
        e::f(3)
            .template choose<List<uint64_t>>(
                List<uint64_t>::cons(4, List<uint64_t>::nil()),
                List<uint64_t>::cons(
                    1, List<uint64_t>::cons(2, List<uint64_t>::nil())))));
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
      return UINT64_C(0);
    } else {
      const auto &[n, _] = std::get<List<uint64_t>::Cons>(_sv.v());
      return n;
    }
  }();
  static inline const uint64_t t_in_function = e::e0().first(
      List<uint64_t>::cons(7, List<uint64_t>::cons(8, List<uint64_t>::nil())));
};
