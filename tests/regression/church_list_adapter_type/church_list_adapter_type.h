#pragma once
/// @file
/// Church numerals stored in a `list church`: `c_zero : church` is
/// declared at the alias, so it is a template over the unfolded
/// quantifier, taking its callable as `F &&`, and as an element it is an
/// adapter at the box.  Fixed: with no slot type stated for the element,
/// the adapter was lowered with no type (CRANE_CHECK_IR: typed lowering, a
/// global lowered without a type).  It is at the use's instantiation of
/// the global.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

template <typename A> struct List;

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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const List<A> *_loop_self = this;
    T1 _loop_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return _loop_a0;
      } else {
        const auto &[a1, a2] = std::get<typename List<A>::Cons>(_sv.v());
        _loop_self = crane_raw(a2);
        _loop_a0 = f(std::move(_loop_a0), a1);
      }
    }
  }
};

struct ChurchListAdapterType {
  using church =
      crane::fn<crane::obj(crane::fn<crane::obj(crane::obj)>, crane::obj)>;

  template <typename T1, typename F0> static T1 c_zero(F0 &&, T1 x) {
    return x;
  }

  template <typename T1, typename F0, typename F1>
    requires std::is_invocable_r_v<T1, F1 &, T1>
  static T1 c_succ(F0 &&c, F1 &&f, const T1 &x) {
    return f(c(std::type_identity<T1>{}, f, x));
  }

  template <typename F0> static uint64_t c_nat(F0 &&c) {
    return c(
        std::type_identity<uint64_t>{},
        [](uint64_t x) { return (x + 1); },
        UINT64_C(0));
  }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const T1 &>
  static T1 cn(F0 &&f, const T1 &x) {
    return c_zero<T1>(f, f(x));
  }

  static inline const uint64_t t_1 = []() {
    return List<church>::cons(
        [](auto &&a0, const auto &a1) -> decltype(auto) {
          return c_zero<crane::obj>(std::forward<decltype(a0)>(a0),
                                    crane_convert<crane::obj>(a1));
        },
        List<church>::cons(
            [](auto &&a0, const auto &a1) -> decltype(auto) {
              return cn<crane::obj>(std::forward<decltype(a0)>(a0),
                                    crane_convert<crane::obj>(a1));
            },
            List<church>::cons(
                []() {
                  return []<typename T1>(crane::fn<T1(T1)> _x0, T1 _x1) -> T1 {
                    return c_succ(
                        []<typename X>(
                            std::type_identity<X>,
                            const std::type_identity_t<crane::fn<X(X)>> &x0_,
                            const X &x1_) -> X { return cn<X>(x0_, x1_); },
                        _x0,
                        _x1);
                  };
                }(),
                List<church>::nil())))
               .template fold_left<uint64_t>(
        [](uint64_t acc, church c) {
          return acc * 3 + c_nat([=, c = std::move(c)]<typename X>(
                               std::type_identity<X>,
                               const std::type_identity_t<crane::fn<X(X)>> &x0_,
                               const X &x1_) -> X {
                             return crane_any_cast<X>(
                                 c(crane_erase_fn<crane::obj>(x0_), x1_));
                           });
        },
        UINT64_C(0));
  }();
};
