#pragma once
/// @file

#include "crane_fn.h"
#include "lazy.h"
#include <atomic>
#include <cstdint>
#include <memory>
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

struct CoindGuard {
  template <typename A> struct Stream {
    // TYPES
    template <typename CraneS0 = Stream<A>> struct Cons_ {
      A a0;
      CraneS0 a1;
    };

    using Cons = Cons_<>;
    using variant_t = std::variant<Cons>;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    Stream() {}

    explicit Stream(Cons _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit Stream(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static Stream<A> cons(A a0, Stream<A> a1) {
      return Stream<A>(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<0>, std::move(a0), std::move(a1)));
    }

    explicit Stream(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

    template <typename F> static Stream<A> lazy_(F &&thunk) {
      return Stream<A>(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  template <typename A> static A hd(const Stream<A> &s) {
    const auto &[x, _] = std::get<typename Stream<A>::Cons>(s.v());
    return x;
  }

  template <typename A> static Stream<A> tl(const Stream<A> &s) {
    const auto &[_, t] = std::get<typename Stream<A>::Cons>(s.v());
    return t;
  }

  template <typename A>
  static Stream<A> iterate(const std::type_identity_t<crane::fn<A(A)>> &f,
                           const A &x) {
    return Stream<A>::lazy_(
        [=, f = f, x = x]() mutable -> typename Stream<A>::Cons {
          return {x, iterate<A>(f, f(x))};
        });
  }

  template <typename A, typename B, typename C>
  static Stream<C> zipWith(const std::type_identity_t<crane::fn<C(A, B)>> &f,
                           const Stream<A> &s1, const Stream<B> &s2) {
    return Stream<C>::lazy_([=, f = f]() mutable -> typename Stream<C>::Cons {
      return {f(hd<A>(s1), hd<B>(s2)),
              zipWith<A, B, C>(f, tl<A>(s1), tl<B>(s2))};
    });
  }

  template <typename A, typename B>
  static Stream<B> smap(const std::type_identity_t<crane::fn<B(A)>> &f,
                        const Stream<A> &s) {
    return Stream<B>::lazy_([=, f = f]() mutable -> typename Stream<B>::Cons {
      return {f(hd<A>(s)), smap<A, B>(f, tl<A>(s))};
    });
  }

  template <typename A, typename S>
  static Stream<A>
  unfold(const std::type_identity_t<crane::fn<std::pair<A, S>(S)>> &f,
         const S &seed) {
    auto [a, s_] = f(seed);
    return Stream<A>::lazy_(
        [=, f = f, a = std::move(a),
         s_ = std::move(s_)]() mutable -> typename Stream<A>::Cons {
          return {std::move(a), unfold<A, S>(f, s_)};
        });
  }

  template <typename A> static List<A> take(uint64_t n, const Stream<A> &s) {
    if (n == 0) {
      return List<A>::nil();
    }
    uint64_t n_ = n - 1;
    return List<A>::cons(hd<A>(s), take<A>(n_, tl<A>(s)));
  }

  static inline const Stream<uint64_t> nats =
      iterate<uint64_t>([](uint64_t x) { return x + 1; }, UINT64_C(0));
  static inline const Stream<uint64_t> evens =
      smap<uint64_t, uint64_t>([](uint64_t n) { return n * 2; }, nats);
  static inline const Stream<uint64_t> fibs =
      unfold<uint64_t, std::pair<uint64_t, uint64_t>>(
          [](std::pair<uint64_t, uint64_t> pat) {
            const auto &[a, b] = pat;
            return std::make_pair(a, std::make_pair(b, a + b));
          },
          std::make_pair(UINT64_C(0), UINT64_C(1)));
  static inline const Stream<uint64_t> sum_stream =
      zipWith<uint64_t, uint64_t, uint64_t>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          nats,
          evens);
  static inline const List<uint64_t> test_nats_5 = take<uint64_t>(5, nats);
  static inline const List<uint64_t> test_evens_5 = take<uint64_t>(5, evens);
  static inline const List<uint64_t> test_fibs_8 = take<uint64_t>(8, fibs);
  static inline const List<uint64_t> test_sum_5 = take<uint64_t>(5, sum_stream);
  static inline const uint64_t test_iterate_hd = hd<uint64_t>(nats);
};
