#pragma once
/// @file
/// A variable whose type reconstruction has not settled yet, applied and then
/// passed where a quantifier is expected: `h 0` is eta-expanded into the type
/// abstraction `fun X => h 0 X`, and unifying `h`'s type there must not solve
/// it, made outside the abstraction, to a type reading the abstraction's `X`.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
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

  List<A> tl() const {
    if (std::holds_alternative<typename List<A>::Nil>(this->v())) {
      return List<A>::nil();
    } else {
      const auto &[_, l_] = std::get<typename List<A>::Cons>(this->v());
      return *l_;
    }
  }

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }
};

struct Rank2MetaScope {
  template <typename X> static List<X> nt3(const List<X> &l) { return l.tl(); }

  template <typename F0> static uint64_t use(F0 &&h) {
    return h(List<uint64_t>::cons(
        UINT64_C(2), List<uint64_t>::cons(
                         UINT64_C(3), List<uint64_t>::cons(
                                          UINT64_C(2),
                                          List<uint64_t>::nil()))))
               .length() +
           h(List<bool>::cons(true,
                              List<bool>::cons(false,
                                               List<bool>::nil())))
               .length();
  }

  template <typename A, typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, const A &>
  static uint64_t app1(F0 &&f, const A &x) {
    return f(x);
  }

  static inline const uint64_t t_1 = []() {
    return app1<crane::fn<List<crane::obj>(uint64_t, List<crane::obj>)>>(
        [](const auto &h) {
          return use([=]<typename X>(const List<X> &x) -> List<X> {
            return [=](List<crane::obj> _pa0) { return h(UINT64_C(0), _pa0); }(
                x);
          });
        },
        [](uint64_t _ee0, List<crane::obj> _ee1) {
          return [](uint64_t) { return nt3<crane::obj>; }(_ee0)(_ee1);
        });
  }();
};
