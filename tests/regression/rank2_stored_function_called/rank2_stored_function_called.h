#pragma once
/// @file
/// Polymorphic functions stored in a list or a record's field, where they are
/// at the box, and called at a type: the arguments are converted as they enter
/// the box (`std::optional<crane::obj>` built from an `std::optional<X>` holds
/// the whole optional in its box), and the results as they leave it. Expected:
/// compiles; <tt>t1 \.\. t8 = 24, 24, 42, 24, 12, 24, 4, 4</tt>.

#include "crane_fn.h"
#include <atomic>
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

  /// Head and tail.
  A hd(A default_) const {
    if (std::holds_alternative<Nil>(this->v())) {
      return default_;
    }
    const auto &[x, _] = std::get<Cons>(this->v());
    return x;
  }
};

struct Rank2StoredFunctionCalled {
  template <typename X> static std::optional<X> f_option(std::optional<X> a) {
    return a;
  }

  template <typename F> static uint64_t u_option(F &&h) {
    auto _cs = h(std::type_identity<uint64_t>{},
                 std::make_optional<uint64_t>(UINT64_C(4)));
    if (_cs.has_value()) {
      const uint64_t &n = *_cs;
      return n;
    }
    return 0;
  }

  static inline const uint64_t t1 = []() {
    return List<crane::fn<std::optional<crane::obj>(std::optional<crane::obj>)>>::cons(
        [](auto &&a0)
             -> decltype(auto) {
              return f_option<crane::obj>(std::forward<decltype(a0)>(a0));
            },
        List<crane::fn<std::optional<crane::obj>(std::optional<crane::obj>)>>::cons(
                [](auto &&a0)
                     -> decltype(auto) {
                      return f_option<crane::obj>(
                          std::forward<decltype(a0)>(a0));
                    },
                List<crane::fn<
                        std::optional<crane::obj>(std::optional<crane::obj>)>>::nil()))
        .template fold_left<uint64_t>(
            [](uint64_t acc, const auto &h) {
              return acc * 5 +
                     u_option([=]<typename X>(std::type_identity<X>,
                                              const std::optional<X> &x)
                                  -> std::optional<X> {
                       return crane_convert<std::optional<X>>(
                           h(crane_convert<std::optional<crane::obj>>(x)));
                     });
            },
            UINT64_C(0));
  }();

  template <typename X>
  static std::optional<X> f_option_list(std::optional<X> a) {
    return f_option<X>(std::move(a));
  }

  template <typename F> static uint64_t u_option_list(F &&h) {
    auto _cs =
        h(std::type_identity<List<uint64_t>>{},
          std::make_optional<List<uint64_t>>(
              List<uint64_t>::cons(4, List<uint64_t>::nil())));
    if (_cs.has_value()) {
      const List<uint64_t> &l = *_cs;
      return l.hd(UINT64_C(0));
    }
    return 0;
  }

  static inline const uint64_t t2 = []() {
    return List<crane::fn<std::optional<crane::obj>(std::optional<crane::obj>)>>::cons(
        [](auto &&a0)
             -> decltype(auto) {
              return f_option_list<crane::obj>(std::forward<decltype(a0)>(a0));
            },
        List<crane::fn<std::optional<crane::obj>(std::optional<crane::obj>)>>::cons(
                [](auto &&a0)
                     -> decltype(auto) {
                      return f_option_list<crane::obj>(
                          std::forward<decltype(a0)>(a0));
                    },
                List<crane::fn<
                        std::optional<crane::obj>(std::optional<crane::obj>)>>::nil()))
        .template fold_left<uint64_t>(
            [](uint64_t acc, const auto &h) {
              return acc * 5 +
                     u_option_list([=]<typename X>(std::type_identity<X>,
                                                   const std::optional<X> &x)
                                       -> std::optional<X> {
                       return crane_convert<std::optional<X>>(
                           h(crane_convert<std::optional<crane::obj>>(x)));
                     });
            },
            UINT64_C(0));
  }();

  template <typename X>
  static std::pair<X, uint64_t> f_pair(std::pair<X, uint64_t> a) {
    return a;
  }

  template <typename F> static uint64_t u_pair(F &&h) {
    std::pair<uint64_t, uint64_t> p =
        h(std::type_identity<uint64_t>{},
          std::make_pair(UINT64_C(3), UINT64_C(4)));
    return p.first + p.second;
  }

  static inline const uint64_t t3 = []() {
    return List<crane::fn<
        std::pair<crane::obj, uint64_t>(std::pair<crane::obj,
                                                  uint64_t>)>>::cons(
        [](auto &&a0)
             -> decltype(auto) {
              return f_pair<crane::obj>(std::forward<decltype(a0)>(a0));
            },
        List<crane::fn<std::pair<crane::obj, uint64_t>(
                std::pair<crane::obj, uint64_t>)>>::cons(
                [](auto &&a0)
                     -> decltype(auto) {
                      return f_pair<crane::obj>(std::forward<decltype(a0)>(a0));
                    },
                List<crane::fn<std::pair<crane::obj, uint64_t>(
                        std::pair<crane::obj,
                                  uint64_t>)>>::nil()))
        .template fold_left<uint64_t>(
            [](uint64_t acc, const auto &h) {
              return acc * 5 +
                     u_pair(
                         [=]<typename X>(std::type_identity<X>,
                                         const std::pair<X,
                                                         uint64_t> &x)
                             -> std::pair<X, uint64_t> {
                           return crane_convert<std::pair<X, uint64_t>>(
                               h(crane_convert<std::pair<crane::obj, uint64_t>>(
                                   x)));
                         });
            },
            UINT64_C(0));
  }();

  template <typename X, typename F> static X f_thunk(F &&a) {
    return a(UINT64_C(1));
  }

  template <typename F> static uint64_t u_thunk(F &&h) {
    return h(std::type_identity<uint64_t>{}, [](uint64_t n) { return n + 3; });
  }

  static inline const uint64_t t4 = []() {
    return List<crane::fn<crane::obj(crane::fn<crane::obj(uint64_t)>)>>::cons(
        [](auto &&a0)
             -> decltype(auto) {
              return f_thunk<crane::obj>(std::forward<decltype(a0)>(a0));
            },
        List<crane::fn<crane::obj(crane::fn<crane::obj(uint64_t)>)>>::cons(
                [](auto &&a0)
                     -> decltype(auto) {
                      return f_thunk<crane::obj>(std::forward<decltype(a0)>(a0));
                    },
                List<crane::fn<crane::obj(crane::fn<crane::obj(uint64_t)>)>>::nil()))
        .template fold_left<uint64_t>(
            [](uint64_t acc, const auto &h) {
              return acc * 5 + u_thunk([=]<typename X>(
                                   std::type_identity<X>,
                                   const std::type_identity_t<
                                       crane::fn<X(uint64_t)>> &x) -> X {
                                 return crane_any_cast<X>(h(crane_convert<
                                     crane::fn<crane::obj(uint64_t)>>(x)));
                               });
            },
            UINT64_C(0));
  }();

  template <typename X, typename F>
    requires std::is_invocable_r_v<X, F &, X> &&
             std::is_invocable_r_v<X, F &, const X &>
  static X f_church(F &&g, const X &x) {
    return g(g(x));
  }

  template <typename F> static uint64_t u_church(F &&h) {
    return h(
        std::type_identity<uint64_t>{},
        [](uint64_t x) { return x + 1; },
        UINT64_C(0));
  }

  static inline const uint64_t t5 = []() {
    return (0 + u_church([]<typename X>(
                    std::type_identity<X>,
                    const std::type_identity_t<crane::fn<X(X)>> &g,
                    const std::type_identity_t<X> &x) -> X {
                  return crane_any_cast<X>([&]() {
                    auto x0 = crane::obj(x);
                    return f_church(crane_erase_fn<crane::obj>(g),
                                    crane_any_cast<crane::obj>(x0));
                  }());
                })) *
           5 +
           u_church(
               []<typename X>(std::type_identity<X>,
                              const std::type_identity_t<crane::fn<X(X)>> &x,
                              const std::type_identity_t<X> &x0) -> X {
                 return crane_any_cast<X>(
                     f_church(crane_erase_fn<crane::obj>(x), crane::obj(x0)));
               });
  }();

  template <typename X> static X f_bare(X x) { return x; }

  template <typename F> static uint64_t u_bare(F &&h) { return h(UINT64_C(4)); }

  static inline const uint64_t t6 =
      (0 + u_bare([]<typename X>(X x) -> X {
        return crane_any_cast<X>(f_bare(crane::obj(std::move(x))));
      })) *
      5 +
      u_bare([]<typename X>(X x) -> X {
        return crane_any_cast<X>(f_bare(crane::obj(std::move(x))));
      });

  /// Stored in a record's field, called through its projection and out of a
  /// match.
  struct r {
    crane::fn<std::optional<crane::obj>(std::optional<crane::obj>)> run;
  };

  template <typename X>
  static std::optional<X> run(const r &r0, const std::optional<X> &x) {
    return crane_convert<std::optional<X>>(
        r0.run(crane_convert<std::optional<crane::obj>>(x)));
  }

  static inline const uint64_t t7 = []() {
    r b = r{[](auto &&a0)
                 -> decltype(auto) {
                  return f_option<crane::obj>(std::forward<decltype(a0)>(a0));
                }};
    return u_option([=, b = std::move(b)]<typename X>(std::type_identity<X>,
                                                      const std::optional<X> &x)
                        -> std::optional<X> { return run<X>(b, x); });
  }();
  static uint64_t through_match(const r &b);
  static inline const uint64_t t8 = through_match(
      r{[](auto &&a0)
             -> decltype(auto) {
              return f_option<crane::obj>(std::forward<decltype(a0)>(a0));
            }});
};
