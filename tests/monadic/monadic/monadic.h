#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

template <typename A> struct List;

struct ListDef {
  /// seq computes the sequence of @p len contiguous integers that starts at
  /// @p start. For instance, `seq 2 3` is `2::3::4::nil`.
  static List<uint64_t> seq(uint64_t start, uint64_t len);
};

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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }
};

struct Monadic {
  template <typename A> static std::optional<A> option_return(const A &x) {
    return std::make_optional<A>(x);
  }

  template <typename A, typename B, typename F1>
  static std::optional<B> option_bind(const std::optional<A> &ma, F1 &&f) {
    if (ma.has_value()) {
      const A &a = *ma;
      return f(a);
    }
    return std::optional<B>();
  }

  static std::optional<uint64_t> safe_div(uint64_t n, uint64_t m);
  static std::optional<uint64_t> safe_sub(uint64_t n, uint64_t m);
  static std::optional<uint64_t> div_then_sub(uint64_t a, uint64_t b,
                                              uint64_t c);
  template <typename S, typename A> using State = crane::fn<std::pair<A, S>(S)>;

  template <typename S, typename A> static State<S, A> state_return(A x) {
    return [=, x = std::move(x)](const S &s) { return std::make_pair(x, s); };
  }

  template <typename S, typename A, typename B>
  static State<S, B>
  state_bind(std::type_identity_t<State<S, A>> ma,
             std::type_identity_t<crane::fn<State<S, B>(A)>> f) {
    return [=, f = std::move(f), ma = std::move(ma)](const S &s) {
      auto [a, s_] = ma(s);
      return crane::apply2(f, std::move(a), std::move(s_));
    };
  }

  template <typename T1> static const State<T1, T1> &state_get() {
    static const State<T1, T1> v =
        [](const auto &s) { return std::make_pair(s, s); };
    return v;
  }

  template <typename S> static State<S, std::monostate> state_put(S s) {
    return [=, s = std::move(s)](S) {
      return std::make_pair(std::monostate{}, s);
    };
  }

  template <typename A>
  static State<uint64_t, uint64_t> count_elements(const List<A> &l) {
    return l.template fold_left<State<uint64_t, uint64_t>>(
        [](crane::fn<std::pair<uint64_t, uint64_t>(uint64_t)> acc, A) {
          return state_bind<uint64_t, uint64_t, uint64_t>(
              std::move(acc), [](uint64_t) {
                return state_bind<uint64_t, uint64_t, uint64_t>(
                    state_get<uint64_t>(), [](uint64_t n) {
                      return state_bind<uint64_t, std::monostate, uint64_t>(
                          state_put<uint64_t>(n + 1), [=](std::monostate) {
                            return state_return<uint64_t, uint64_t>(n);
                          });
                    });
              });
        },
        state_return<uint64_t, uint64_t>(UINT64_C(0)));
  }

  static State<std::pair<uint64_t, uint64_t>, std::monostate>
  fib_state(uint64_t n);
  static uint64_t fib(uint64_t n);
  static inline const std::optional<uint64_t> test_return =
      option_return<uint64_t>(UINT64_C(42));
  static inline const std::optional<uint64_t> test_bind_some =
      option_bind<uint64_t, uint64_t>(
          std::make_optional<uint64_t>(UINT64_C(10)),
          [](uint64_t x) { return std::make_optional<uint64_t>(x + 1); });
  static inline const std::optional<uint64_t> test_bind_none =
      option_bind<uint64_t, uint64_t>(
          std::optional<uint64_t>(),
          [](uint64_t x) { return std::make_optional<uint64_t>(x + 1); });
  static inline const std::optional<uint64_t> test_safe_div_ok =
      safe_div(10, 3);
  static inline const std::optional<uint64_t> test_safe_div_zero =
      safe_div(10, 0);
  static inline const std::optional<uint64_t> test_chain_ok =
      div_then_sub(20, 4, 2);
  static inline const std::optional<uint64_t> test_chain_fail =
      div_then_sub(20, 0, 2);
  static inline const std::pair<uint64_t, uint64_t> test_state =
      count_elements<uint64_t>(List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(
              UINT64_C(2),
              List<uint64_t>::cons(
                  UINT64_C(3),
                  List<uint64_t>::cons(
                      UINT64_C(4),
                      List<uint64_t>::cons(UINT64_C(5),
                                           List<uint64_t>::nil()))))))(
          UINT64_C(0));
  static inline const uint64_t test_state_fib = fib(5);
};
