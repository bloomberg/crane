#pragma once
/// @file
/// Church numerals stored in a `list church`: `c_zero : church` is declared at
/// the alias, so it is a template over the unfolded quantifier, taking its
/// callable as `F &&`, and as an element it is an adapter at the box. Fixed:
/// with no slot type stated for the element, the adapter was lowered with no
/// type (CRANE_CHECK_IR: typed lowering, a global lowered without a type). It
/// is at the use's instantiation of the global.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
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

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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
};

struct ChurchListAdapterType {
  using church =
      crane::fn<crane::obj(crane::fn<crane::obj(crane::obj)>, crane::obj)>;

  template <typename X, typename F> static X c_zero(F &&, X x) { return x; }

  template <typename X, typename F, typename G>
    requires std::is_invocable_r_v<X, G &, X>
  static X c_succ(F &&c, G &&f, const X &x) {
    return f(c(std::type_identity<X>{}, f, x));
  }

  template <typename F> static uint64_t c_nat(F &&c) {
    return c(
        std::type_identity<uint64_t>{},
        [](uint64_t x) { return x + 1; },
        UINT64_C(0));
  }

  template <typename X, typename F>
    requires std::is_invocable_r_v<X, F &, const X &>
  static X cn(F &&f, const X &x) {
    return c_zero<X>(f, f(x));
  }

  static inline const uint64_t t_1 = []() {
    return List<church>::of({
        [](auto &&a0, const auto &a1)
             -> decltype(auto) {
              return c_zero<crane::obj>(std::forward<decltype(a0)>(a0),
                                        crane_convert<crane::obj>(a1));
            },
        [](auto &&a0, const auto &a1)
             -> decltype(auto) {
              return cn<crane::obj>(std::forward<decltype(a0)>(a0),
                                    crane_convert<crane::obj>(a1));
            },
        []() {
          return []<typename T1>(crane::fn<T1(T1)> _x0, T1 _x1) -> T1 {
            return c_succ(
                []<typename X>(std::type_identity<X>,
                               const std::type_identity_t<crane::fn<X(X)>> &x,
                               const std::type_identity_t<X> &x0) -> X {
                  return cn<X>(x, x0);
                },
                std::move(_x0),
                _x1);
          };
        }()})
        .template fold_left<uint64_t>(
            [](uint64_t acc, const church &c) {
              return acc * 3 +
                     c_nat([=, c = c]<typename X>(
                         std::type_identity<X>,
                         const std::type_identity_t<crane::fn<X(X)>> &x,
                         const std::type_identity_t<X> &x0) -> X {
                       return crane_any_cast<X>(
                           c(crane_erase_fn<crane::obj>(x), crane::obj(x0)));
                     });
            },
            UINT64_C(0));
  }();
};
