#pragma once
/// @file
/// Polymorphic functions taken as arguments and instantiated at function types:
/// the generic lambda groups its arguments as its own type does, whatever it is
/// instantiated at, so `b (nat -> nat) f S 0` is `b(tag, f, S)(0)`; the tag
/// alone gives the variable; and a generic lambda's variable does not hide the
/// one of the template around it. Expected: compiles; `t1 = 4`, `t2 = 14`,
/// `t3 = 5`, `t4 = 6`, `t5 = 9`, `t6 = 8`, `t7 = 9`, `t8 = 16`, `t9 = 9`,
/// `t10 = 8`, `t11 = 9`, `t12 = 9`.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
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
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }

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

struct Rank2InstantiatedAtFunction {
  using church =
      crane::fn<crane::obj(crane::fn<crane::obj(crane::obj)>, crane::obj)>;

  template <typename X, typename F>
    requires std::is_invocable_r_v<X, F &, X> &&
             std::is_invocable_r_v<X, F &, const X &>
  static X two(F &&f, const X &x) {
    return f(f(x));
  }

  template <typename X, typename F>
    requires std::is_invocable_r_v<X, F &, X> &&
             std::is_invocable_r_v<X, F &, const X &>
  static X three(F &&f, const X &x) {
    return f(f(f(x)));
  }

  template <typename F> static uint64_t app(F &&h) { return h(UINT64_C(2)); }

  /// More arguments than the variable's quantifier takes.
  template <typename F> static uint64_t at_fn(F &&b) {
    return b(
        std::type_identity<crane::fn<uint64_t(uint64_t)>>{},
        [](crane::fn<uint64_t(uint64_t)> f) {
          return [=, f = std::move(f)](uint64_t x) { return f(f(x)); };
        },
        [](uint64_t x) { return x + 1; })(UINT64_C(0));
  }

  template <typename F> static uint64_t at_binary(F &&b) {
    return b(
        std::type_identity<crane::fn<uint64_t(uint64_t, uint64_t)>>{},
        [](crane::fn<uint64_t(uint64_t, uint64_t)> f) {
          return [=, f = std::move(f)](uint64_t x, uint64_t y) {
            return f(y, x) + 1;
          };
        },
        [](uint64_t x, uint64_t y) { return x * 2 + y; })(UINT64_C(1),
                                                          UINT64_C(5));
  }

  static inline const uint64_t t1 = at_fn([]<typename X>(
      std::type_identity<X>, const std::type_identity_t<crane::fn<X(X)>> &x,
      const std::type_identity_t<X> &x0) -> X { return two<X>(x, x0); });
  static inline const uint64_t t2 = at_binary([]<typename X>(
      std::type_identity<X>, const std::type_identity_t<crane::fn<X(X)>> &x,
      const std::type_identity_t<X> &x0) -> X { return three<X>(x, x0); });

  /// As many, answering a function: bound, passed, mapped, or given some of its
  /// own arguments.
  template <typename F> static uint64_t bound(F &&b) {
    return b(
        std::type_identity<crane::fn<uint64_t(uint64_t)>>{},
        [](crane::fn<uint64_t(uint64_t)> f) {
          return [=, f = std::move(f)](uint64_t x) { return f(f(x)); };
        },
        [](uint64_t x) { return x + 1; })(UINT64_C(1));
  }

  template <typename F> static uint64_t passed(F &&b) {
    return app(b(
        std::type_identity<crane::fn<uint64_t(uint64_t)>>{},
        [](crane::fn<uint64_t(uint64_t)> f) {
          return [=, f = std::move(f)](uint64_t x) { return f(f(x)); };
        },
        [](uint64_t x) { return x + 1; }));
  }

  template <typename F> static uint64_t mapped(F &&b) {
    return List<uint64_t>::cons(0,
                                List<uint64_t>::cons(1,
                                                     List<uint64_t>::nil()))
        .template map<uint64_t>(b(
            std::type_identity<crane::fn<uint64_t(uint64_t)>>{},
            [](crane::fn<uint64_t(uint64_t)> f) {
              return [=, f = std::move(f)](uint64_t x) { return f(f(x)); };
            },
            [](uint64_t x) { return x + 1; }))
        .template fold_left<uint64_t>(
            [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
            UINT64_C(0));
  }

  template <typename F> static uint64_t given_some(F &&b) {
    return app([=](uint64_t _sat0) {
      return b(
          std::type_identity<crane::fn<uint64_t(uint64_t, uint64_t)>>{},
          [](crane::fn<uint64_t(uint64_t, uint64_t)> f) {
            return [=, f = std::move(f)](uint64_t x, uint64_t y) {
              return f(y, x);
            };
          },
          [](uint64_t x, uint64_t y) { return x * 3 + y; })(UINT64_C(2), _sat0);
    });
  }

  static inline const uint64_t t3 = bound([]<typename X>(
      std::type_identity<X>, const std::type_identity_t<crane::fn<X(X)>> &x,
      const std::type_identity_t<X> &x0) -> X { return two<X>(x, x0); });
  static inline const uint64_t t4 = passed([]<typename X>(
      std::type_identity<X>, const std::type_identity_t<crane::fn<X(X)>> &x,
      const std::type_identity_t<X> &x0) -> X { return two<X>(x, x0); });
  static inline const uint64_t t5 = mapped([]<typename X>(
      std::type_identity<X>, const std::type_identity_t<crane::fn<X(X)>> &x,
      const std::type_identity_t<X> &x0) -> X { return two<X>(x, x0); });
  static inline const uint64_t t6 = given_some([]<typename X>(
      std::type_identity<X>, const std::type_identity_t<crane::fn<X(X)>> &x,
      const std::type_identity_t<X> &x0) -> X { return three<X>(x, x0); });

  /// Exponentiation: an instance given to another, under a quantifier of its
  /// own, twice over, and chosen by a condition.
  template <typename X, typename F, typename G, typename H>
  static X exp(F &&a, G &&b, H &&x, const X &x0) {
    return b(
        std::type_identity<crane::fn<X(X)>>{},
        [&]() {
          crane::fn<X(crane::fn<X(X)>, X)> _rg =
              crane::bind_front(a, std::type_identity<X>{});
          return [=, _rg = std::move(_rg)](crane::fn<X(X)> _rg0_0) {
            return [=, _rg = _rg](X _rg1_0) { return _rg(_rg0_0, _rg1_0); };
          };
        }(),
        x)(x0);
  }

  template <typename X, typename F, typename G, typename H, typename I>
  static X exp2(F &&a, G &&b, H &&c, I &&x, const X &x0) {
    return c(
        std::type_identity<crane::fn<X(crane::fn<X(X)>, X)>>{},
        [&]() {
          crane::fn<crane::fn<X(X)>(crane::fn<crane::fn<X(X)>(crane::fn<X(X)>)>,
                                    crane::fn<X(X)>)> _rg =
              crane::bind_front(b, std::type_identity<crane::fn<X(X)>>{});
          return [=, _rg = std::move(_rg)](
              crane::fn<X(crane::fn<X(X)>, X)> _rg0_0) {
            return [=, _rg = _rg](crane::fn<X(X)> _rg1_0, X _rg1_1) {
              return _rg(
                  [=, _rg0_0 = _rg0_0](crane::fn<X(X)> _rg2_0) {
                    return [=, _rg0_0 = _rg0_0](X _rg3_0) {
                      return _rg0_0(_rg2_0, _rg3_0);
                    };
                  },
                  _rg1_0)(_rg1_1);
            };
          };
        }(),
        crane::bind_front(a, std::type_identity<X>{}))(x, x0);
  }

  template <typename X, typename F, typename G, typename H>
  static X exp_if(F &&a, G &&b, bool c, H &&x, const X &x0) {
    return b(
        std::type_identity<crane::fn<X(X)>>{},
        c
            ? crane::fn<crane::fn<X(X)>(crane::fn<X(X)>)>([&]() {
              crane::fn<X(crane::fn<X(X)>, X)> _rg =
                  crane::bind_front(a, std::type_identity<X>{});
              return [=, _rg = std::move(_rg)](crane::fn<X(X)> _rg0_0) {
                return [=, _rg = _rg](X _rg1_0) { return _rg(_rg0_0, _rg1_0); };
              };
            }())
            : crane::fn<crane::fn<X(X)>(crane::fn<X(X)>)>(
                  [](crane::fn<X(X)> f) { return f; }),
        x)(x0);
  }

  template <typename X, typename F> static X nested(F &&x, const X &x0) {
    return exp<X>(
        []<typename X0>(std::type_identity<X0>,
                        const std::type_identity_t<crane::fn<X0(X0)>> &f,
                        const std::type_identity_t<X0> &x1) -> X0 {
          return f(f(x1));
        },
        []<typename X0>(std::type_identity<X0>,
                        const std::type_identity_t<crane::fn<X0(X0)>> &x1,
                        const std::type_identity_t<X0> &x2) -> X0 {
          return three<X0>(x1, x2);
        },
        x,
        x0);
  }

  static inline const uint64_t t7 = exp<uint64_t>(
      []<typename X>(std::type_identity<X>,
                     const std::type_identity_t<crane::fn<X(X)>> &x,
                     const std::type_identity_t<X> &x0) -> X {
        return three<X>(x, x0);
      },
      []<typename X>(std::type_identity<X>,
                     const std::type_identity_t<crane::fn<X(X)>> &x,
                     const std::type_identity_t<X> &x0) -> X {
        return two<X>(x, x0);
      },
      [](uint64_t x) { return x + 1; },
      0);
  static inline const uint64_t t8 = exp2<uint64_t>(
      []<typename X>(std::type_identity<X>,
                     const std::type_identity_t<crane::fn<X(X)>> &x,
                     const std::type_identity_t<X> &x0) -> X {
        return two<X>(x, x0);
      },
      []<typename X>(std::type_identity<X>,
                     const std::type_identity_t<crane::fn<X(X)>> &x,
                     const std::type_identity_t<X> &x0) -> X {
        return two<X>(x, x0);
      },
      []<typename X>(std::type_identity<X>,
                     const std::type_identity_t<crane::fn<X(X)>> &x,
                     const std::type_identity_t<X> &x0) -> X {
        return two<X>(x, x0);
      },
      [](uint64_t x) { return x + 1; },
      0);
  static inline const uint64_t t9 = exp_if<uint64_t>(
      []<typename X>(std::type_identity<X>,
                     const std::type_identity_t<crane::fn<X(X)>> &x,
                     const std::type_identity_t<X> &x0) -> X {
        return three<X>(x, x0);
      },
      []<typename X>(std::type_identity<X>,
                     const std::type_identity_t<crane::fn<X(X)>> &x,
                     const std::type_identity_t<X> &x0) -> X {
        return two<X>(x, x0);
      },
      true,
      [](uint64_t x) { return x + 1; },
      0);
  static inline const uint64_t t10 =
      nested<uint64_t>([](uint64_t x) { return x + 1; }, 0);

  /// The variable itself a parameter, and two variables.
  template <typename F> static uint64_t id_at(F &&h) {
    return crane::apply2(h, h, UINT64_C(4)) +
           h([](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; })(
               UINT64_C(2), UINT64_C(3));
  }

  template <typename F> static uint64_t const_at(F &&h) {
    return h(
        std::type_identity<crane::fn<uint64_t(uint64_t)>>{},
        std::type_identity<uint64_t>{},
        [](uint64_t x) { return x + 1; },
        UINT64_C(9))(UINT64_C(3)) +
           app(crane::bind_front(h, std::type_identity<uint64_t>{},
                                 std::type_identity<uint64_t>{}, UINT64_C(5)));
  }

  static inline const uint64_t t11 =
      id_at([]<typename X>(X x) -> X { return x; });
  static inline const uint64_t t12 = const_at(
      []<typename X,
      typename Y>(std::type_identity<X>, std::type_identity<Y>,
                  std::type_identity_t<X> x,
                  const std::type_identity_t<Y> &) -> X { return x; });
};
