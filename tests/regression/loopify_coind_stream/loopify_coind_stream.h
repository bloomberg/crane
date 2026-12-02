#pragma once
/// @file

#include "crane_fn.h"
#include "lazy.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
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

struct LoopifyCoindStream {
  template <typename A> struct stream {
    // TYPES
    template <typename CraneS0 = stream<A>> struct Scons_ {
      A a0;
      CraneS0 a1;
    };

    using Scons = Scons_<>;
    using variant_t = std::variant<Scons>;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    stream() {}

    explicit stream(Scons _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit stream(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static stream<A> scons(A a0, stream<A> a1) {
      return stream<A>(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<0>, std::move(a0), std::move(a1)));
    }

    explicit stream(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

    template <typename F> static stream<A> lazy_(F &&thunk) {
      return stream<A>(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  template <typename A> static A hd(const stream<A> &s) {
    const auto &[x, _] = std::get<typename stream<A>::Scons>(s.v());
    return x;
  }

  template <typename A> static stream<A> tl(const stream<A> &s) {
    const auto &[_, xs] = std::get<typename stream<A>::Scons>(s.v());
    return xs;
  }

  template <typename A> static List<A> take(uint64_t n, const stream<A> &s) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    stream<A> cur_s = s;
    while (n != 0) {
      auto _cell = typename List<A>::Cons(hd<A>(cur_s), nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
      cur_s = tl<A>(cur_s);
      --n;
      continue;
    }
    auto _value = List<A>::nil();
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  template <typename A>
  static stream<A> iterate(const std::type_identity_t<crane::fn<A(A)>> &f,
                           const A &x) {
    return stream<A>::lazy_(
        [=, f = f, x = x]() mutable -> typename stream<A>::Scons {
          return {x, iterate<A>(f, f(x))};
        });
  }

  template <typename A, typename B>
  static stream<B> smap(const std::type_identity_t<crane::fn<B(A)>> &f,
                        const stream<A> &s) {
    return stream<B>::lazy_([=, f = f]() mutable -> typename stream<B>::Scons {
      return {f(hd<A>(s)), smap<A, B>(f, tl<A>(s))};
    });
  }

  template <typename A, typename B, typename C>
  static stream<C> zipWith(const std::type_identity_t<crane::fn<C(A, B)>> &f,
                           const stream<A> &s1, const stream<B> &s2) {
    return stream<C>::lazy_([=, f = f]() mutable -> typename stream<C>::Scons {
      return {f(hd<A>(s1), hd<B>(s2)),
              zipWith<A, B, C>(f, tl<A>(s1), tl<B>(s2))};
    });
  }

  template <typename A, typename S>
  static stream<A>
  unfold(const std::type_identity_t<crane::fn<std::pair<A, S>(S)>> &f,
         const S &seed) {
    auto [a, s_] = f(seed);
    return stream<A>::lazy_(
        [=, f = f, a = std::move(a),
         s_ = std::move(s_)]() mutable -> typename stream<A>::Scons {
          return {std::move(a), unfold<A, S>(f, s_)};
        });
  }

  static inline const stream<uint64_t> nats =
      iterate<uint64_t>([](uint64_t x) { return x + 1; }, UINT64_C(0));
  static inline const stream<uint64_t> doubled =
      smap<uint64_t, uint64_t>([](uint64_t n) { return n * 2; }, nats);
  static inline const stream<uint64_t> sum_stream =
      zipWith<uint64_t, uint64_t, uint64_t>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          nats,
          doubled);
  static inline const stream<uint64_t> fibs =
      unfold<uint64_t, std::pair<uint64_t, uint64_t>>(
          [](std::pair<uint64_t, uint64_t> pat) {
            const auto &[a, b] = pat;
            return std::make_pair(a, std::make_pair(b, a + b));
          },
          std::make_pair(UINT64_C(0), UINT64_C(1)));
  static inline const List<uint64_t> test_nats_5 = take<uint64_t>(5, nats);
  static inline const List<uint64_t> test_doubled_5 =
      take<uint64_t>(5, doubled);
  static inline const List<uint64_t> test_sum_5 = take<uint64_t>(5, sum_stream);
  static inline const List<uint64_t> test_fibs_8 = take<uint64_t>(8, fibs);
};
