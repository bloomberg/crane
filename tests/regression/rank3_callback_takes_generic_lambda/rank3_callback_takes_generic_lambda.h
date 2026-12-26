#pragma once
/// @file
/// Functions whose parameter is a function of a polymorphic function: the
/// callback is given a generic lambda, not a function at the box, and a
/// definition passed as the callback goes under one taking `auto &&`. Expected:
/// compiles; `t1 = 13`, `t2 = 17`, `t3 = 95`, `t4 = 565`, `t5 = 16`, `t6 = 6`.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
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
  explicit List(crane::source_node<List<U>> _node)
      : v_([&](const List<U> &_other) -> variant_t {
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
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  List(const List<U> &_other) : List(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](List<A> &_to, const List<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename List<U>::Cons>(&_from.v())) {
            if (_src->l) {
              std::get<Cons>(_to.v_mut())
                  .l = std::make_shared<List<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Cons>(_to.v_mut()).l, _src->l);
            }
          }
        });
  }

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

  /// Head and tail.
  A hd(A default_) const {
    if (std::holds_alternative<Nil>(this->v())) {
      return default_;
    }
    const auto &[x, _] = std::get<Cons>(this->v());
    return x;
  }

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

struct Rank3CallbackTakesGenericLambda {
  using ht = crane::fn<List<crane::obj>(std::optional<crane::obj>)>;

  template <typename X> static List<X> nt(const std::optional<X> &a) {
    return a.has_value() ? List<X>::cons(*a, List<X>::nil()) : List<X>::nil();
  }

  template <typename F> static uint64_t use(F &&h) {
    return h(std::type_identity<uint64_t>{},
             std::make_optional<uint64_t>(UINT64_C(3)))
               .length() +
           h(std::type_identity<uint64_t>{},
             std::make_optional<uint64_t>(UINT64_C(4)))
               .hd(UINT64_C(0));
  }

  /// Given a definition, and a function written in place.
  template <typename F> static uint64_t both(F &&k) {
    return k([]<typename X>(std::type_identity<X>,
                            const std::optional<X> &x) -> List<X> {
      return nt<X>(x);
    }) +
           k([]<typename X>(std::type_identity<X>,
                            const std::optional<X> &a) -> List<X> {
             if (a.has_value()) {
               const X &x = *a;
               return List<X>::cons(
                   x, List<X>::cons(x, List<X>::cons(x, List<X>::nil())));
             }
             return List<X>::nil();
           }) +
           1;
  }

  static inline const uint64_t t1 = both([](auto &&_ec0) { return use(_ec0); });
  static inline const uint64_t t2 = both([](auto h) {
    return h(std::type_identity<bool>{},
             std::make_optional<bool>(true))
               .length() +
           h(std::type_identity<uint64_t>{},
             std::make_optional<uint64_t>(UINT64_C(1)))
               .length() +
           UINT64_C(4);
  });

  /// Beside another argument, on either side.
  template <typename F> static uint64_t before(F &&k) {
    return k(
        []<typename X>(std::type_identity<X>,
                       const std::optional<X> &x) -> List<X> {
          return nt<X>(x);
        },
        UINT64_C(3));
  }

  template <typename F> static uint64_t after(F &&k) {
    return k(
        UINT64_C(3), []<typename X>(std::type_identity<X>,
                                    const std::optional<X> &x) -> List<X> {
                       return nt<X>(x);
                     });
  }

  static inline const uint64_t t3 =
      before([](auto h, uint64_t n) { return use(std::move(h)) + n; }) * 10 +
      after([](uint64_t n, auto h) { return use(std::move(h)) * n; });

  /// Passed on, wrapped in a function that captures it, and let-bound.
  template <typename F> static uint64_t only(F &&k) {
    return k([]<typename X>(std::type_identity<X>,
                            const std::optional<X> &x) -> List<X> {
      return nt<X>(x);
    });
  }

  template <typename F> static uint64_t forward(F &&k) { return only(k); }

  template <typename F> static uint64_t wrap(F &&k) {
    return only([=](auto h) { return k(std::move(h)) + 1; });
  }

  template <typename F> static uint64_t bound(F &&k) { return only(k); }

  static inline const uint64_t t4 =
      forward([](auto &&_ec0) { return use(_ec0); }) * 100 +
      wrap([](auto &&_ec0) { return use(_ec0); }) * 10 +
      bound([](auto &&_ec0) { return use(_ec0); });

  /// Called by a fixpoint, and answering any type.
  template <typename F> static uint64_t times(F &&k, uint64_t n) {
    if (n == 0) {
      return 0;
    }
    uint64_t m = n - 1;
    return k([]<typename X>(std::type_identity<X>,
                            const std::optional<X> &x) -> List<X> {
      return nt<X>(x);
    }) +
           times(k, m);
  }

  template <typename R, typename F> static R answer(F &&k) {
    return k([]<typename X>(std::type_identity<X>,
                            const std::optional<X> &x) -> List<X> {
      return nt<X>(x);
    });
  }

  static inline const uint64_t t5 =
      times([](auto &&_ec0) { return use(_ec0); }, 3) +
      answer<List<uint64_t>>([](auto h) {
        return h(std::type_identity<uint64_t>{},
                 std::make_optional<uint64_t>(UINT64_C(2)));
      })
          .length();

  /// One quantifier deeper: the callback takes a function like
  /// `Rank3CallbackTakesGenericLambda::only`.
  template <typename F> static uint64_t rank4(F &&j) {
    return j([](auto &&_ec0) { return use(_ec0); }) + 1;
  }

  static inline const uint64_t t6 =
      rank4([](auto &&_ec0) { return only(_ec0); });
};
