#pragma once
/// @file
/// From qedb's verified SQL parser (Crane fe01f01ed): a lambda whose type is a
/// type-level fixpoint (`curried ys R`) with a function result
/// `R = nat -> nat`, here a partial application `fun _ => g None`.
/// `crane_erase_fn` boxes the inner C++ lambda as it is, and `apply1` reads the
/// result back with `crane_any_cast<crane::fn<uint64_t(uint64_t)>>`:
/// std::bad_any_cast at run time; `test` should be 15. In qedb, the same shape
/// (`fun _ => seq_restart None`,
/// `seq_restart : option Z -> sequence_options -> sequence_options`) with `R`
/// the nonterminal's value type `nt_value x` does not compile instead: the
/// `None` is `std::optional<crane::obj>` where `std::optional<mpz_class>` is
/// expected.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <stdexcept>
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
};

struct TypefixCurriedFnResult {
  enum class Sym { A, B };

  template <typename P> static P sym_rect(P a, P b, Sym s) {
    switch (s) {
    case Sym::A: {
      return a;
    }
    case Sym::B: {
      return b;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P sym_rec(P a, P b, Sym s) {
    return sym_rect<P>(std::move(a), std::move(b), s);
  }

  using semty = crane::obj;
  template <typename R = void> using curried = crane::obj;

  template <typename R> static R apply1(const List<Sym> &ys, curried<R> r) {
    if (std::holds_alternative<List<Sym>::Nil>(ys.v())) {
      return crane_any_cast<R>(std::move(r));
    }
    const auto &[s, ys_] = std::get<List<Sym>::Cons>(ys.v());
    switch (s) {
    case Sym::A: {
      return apply1<R>(*ys_, crane::any_cast<crane::fn<crane::obj(crane::obj)>>(
                                 std::move(r))(UINT64_C(1)));
    }
    case Sym::B: {
      return apply1<R>(*ys_, crane::any_cast<crane::fn<crane::obj(crane::obj)>>(
                                 std::move(r))(true));
    }
    default:
      std::unreachable();
    }
  }

  static uint64_t g(std::optional<uint64_t> c, uint64_t n);
  static inline const curried<crane::fn<uint64_t(uint64_t)>> act =
      crane_erase_fn([](bool) {
        return [](uint64_t _x0) -> uint64_t {
          return g(std::optional<uint64_t>(), _x0);
        };
      });
  static inline const uint64_t test = apply1<crane::fn<uint64_t(uint64_t)>>(
      List<Sym>::cons(Sym::B, List<Sym>::nil()), act)(UINT64_C(5));
};
