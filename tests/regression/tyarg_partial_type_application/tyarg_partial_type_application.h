#pragma once
/// @file
/// A call that writes only some of its callee's type arguments, and a
/// polymorphic global used as a value with none written. The supplied arguments
/// keep their variables; the rest are open, to be found from the values or left
/// to deduction -- never a neighbour's argument.
/// - `bindo {A B}` applied to one type argument, then its values.
/// - `liftO`, a monadic map through a class over a type constructor, named with
/// its carrier only.
/// - `List.map` handed the bare polymorphic `twice`.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <optional>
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &>
  List<T1> map(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      auto _cell = typename List<T1>::Cons(f(a), nullptr);
      List<T1> &_node =
          _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
      cur = l0.get();
    }
    auto _value = List<T1>::nil();
    (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

template <typename I>
concept Mon = requires {
  typename I::template M<crane::obj>;
  {
    I::template ret<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
  {
    I::template bnd<crane::obj, crane::obj>(
        std::declval<typename I::template M<crane::obj>>(),
        std::declval<crane::fn<typename I::template M<crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
};

struct TyargPartialTypeApplication {
  template <typename A, typename B, typename F>
  static std::optional<B> bindo(const std::optional<A> &o, F &&k) {
    if (o.has_value()) {
      const A &a = *o;
      return k(a);
    }
    return std::optional<B>();
  }

  template <typename B, typename F>
  static std::optional<B> bind_nat(std::optional<uint64_t> o, F &&k) {
    return bindo<uint64_t, B>(o, k);
  }

  static inline const std::optional<bool> bound = bind_nat<bool>(
      std::make_optional<uint64_t>(UINT64_C(3)),
      [](uint64_t n) { return std::make_optional<bool>(n == 3); });

  template <Mon MonI, typename A>
  static typename MonI::template M<A> ret(const A &x) {
    return MonI::template ret<A>(x);
  }

  template <Mon MonI, typename A, typename B, typename F>
  static typename MonI::template M<B> bnd(typename MonI::template M<A> x,
                                          F &&x0) {
    return MonI::template bnd<A, B>(std::move(x), x0);
  }

  struct Mon_option {
    template <typename A0> using M = std::optional<A0>;

    template <typename A0> static std::optional<A0> ret(A0 a) {
      return std::make_optional<A0>(std::move(a));
    }

    template <typename A0, typename A1>
    static std::optional<A1> bnd(std::optional<A0> o,
                                 crane::fn<std::optional<A1>(A0)> k) {
      if (o.has_value()) {
        const A0 &a = *o;
        return k(a);
      }
      return std::optional<A1>();
    }
  };

  static_assert(Mon<Mon_option>);

  template <Mon MonI, typename A, typename B>
  static typename MonI::template M<B>
  liftO(const std::type_identity_t<crane::fn<B(A)>> &f,
        typename MonI::template M<A> m) {
    return MonI::template bnd<A, B>(std::move(m), [=, f = f](const A &a) {
      return MonI::template ret<B>(f(a));
    });
  }

  template <typename A, typename B, typename F>
  static std::optional<B> lift_opt(F &&f, const std::optional<A> &m) {
    return liftO<Mon_option, A, B>(f, m);
  }

  static inline const std::optional<uint64_t> lifted =
      lift_opt<uint64_t, uint64_t>(
          [](uint64_t x) { return x + 1; },
          std::make_optional<uint64_t>(UINT64_C(4)));

  template <typename A> static std::pair<A, A> twice(const A &x) {
    return std::make_pair(x, x);
  }

  static inline const List<std::pair<uint64_t, uint64_t>> doubled =
      List<uint64_t>::cons(1,
                           List<uint64_t>::cons(2,
                                                List<uint64_t>::nil()))
          .template map<std::pair<uint64_t, uint64_t>>(twice<uint64_t>);
  static inline const uint64_t first_of_doubled = []() {
    auto &&_sv = doubled;
    if (std::holds_alternative<List<std::pair<uint64_t, uint64_t>>::Nil>(
            _sv.v())) {
      return UINT64_C(0);
    } else {
      const auto &[p, _] =
          std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_sv.v());
      const auto &[a, _] = p;
      return a;
    }
  }();
};
