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

  List<A> tl() const {
    if (std::holds_alternative<Nil>(this->v())) {
      return List<A>::nil();
    }
    const auto &[_, l_] = std::get<Cons>(this->v());
    return *l_;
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

struct Rank2MetaScope {
  template <typename X> static List<X> nt3(const List<X> &l) { return l.tl(); }

  template <typename F> static uint64_t use(F &&h) {
    return h(List<uint64_t>::of({2, 3, 2})).length() +
           h(List<bool>::cons(true,
                              List<bool>::cons(false,
                                               List<bool>::nil())))
               .length();
  }

  template <typename A, typename F>
    requires std::is_invocable_r_v<uint64_t, F &, const A &>
  static uint64_t app1(F &&f, const A &x) {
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
