#pragma once
/// @file
/// From qedb's verified SQL parser (Parser/Definitions.v's identity options,
/// `fun _ p => (fst p, seq_restart None (snd p))`; Crane 0aeb96658): a lambda
/// whose type is a type-level fixpoint (`curried ys R`,
/// `R = option bool * opts`) is applied by `apply` to the argument
/// `(Some true, Opts (Some 4) 2)`, built under a boxed slot. The record `opts`
/// is built with its field at the box's shape,
/// `opts{std::make_optional<crane::obj>(crane::obj(4)), 2}`, where
/// `opts::start` is `std::optional<uint64_t>`: no viable conversion, it does
/// not compile. The record counterpart of typefix_curried_none_obj (a
/// constructor field declared at a closed type, fixed). The `None` passed to
/// `restart` in `act` is already built at `std::optional<uint64_t>`. Expected:
/// `test` is 1.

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

struct TypefixCurriedNoneArg {
  struct opts {
    std::optional<uint64_t> start;
    uint64_t step;
  };

  static opts restart(std::optional<uint64_t> n, const opts &o);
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

  template <typename R> static R apply(const List<Sym> &ys, curried<R> r) {
    if (std::holds_alternative<List<Sym>::Nil>(ys.v())) {
      return crane_any_cast<R>(std::move(r));
    }
    const auto &[s, ys_] = std::get<List<Sym>::Cons>(ys.v());
    switch (s) {
    case Sym::A: {
      return apply<R>(*ys_, crane::any_cast<crane::fn<crane::obj(crane::obj)>>(
                                std::move(r))(UINT64_C(1)));
    }
    case Sym::B: {
      return apply<R>(
          *ys_,
          crane::any_cast<crane::fn<crane::obj(crane::obj)>>(std::move(r))(
              std::make_pair(
                  crane::obj(std::make_optional<crane::obj>(crane::obj(true))),
                  crane::obj(opts{
                      std::make_optional<crane::obj>(crane::obj(UINT64_C(4))),
                      2}))));
    }
    default:
      std::unreachable();
    }
  }

  static inline const curried<std::pair<std::optional<bool>, opts>> act =
      crane_erase_fn(
          [](uint64_t, const std::pair<std::optional<bool>, opts> &p) {
            return std::make_pair(p.first,
                                  restart(std::optional<uint64_t>(), p.second));
          });
  static inline const uint64_t test = []() -> uint64_t {
    auto _cs =
        apply<std::pair<std::optional<bool>, opts>>(
            List<Sym>::cons(Sym::A, List<Sym>::cons(Sym::B, List<Sym>::nil())),
            act)
            .second.start;
    if (_cs.has_value()) {
      const uint64_t &k = *_cs;
      return k + UINT64_C(10);
    } else {
      return 1;
    }
  }();
};
