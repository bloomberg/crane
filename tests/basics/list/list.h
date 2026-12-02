#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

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

  template <typename T1, typename F1> T1 list_rect(T1 f, F1 &&f0) const {
    if (std::holds_alternative<typename List<A>::Nil>(this->v())) {
      return f;
    } else {
      const auto &[y, l0] = std::get<typename List<A>::Cons>(this->v());
      return f0(y, *l0, l0->template list_rect<T1>(std::move(f), f0));
    }
  }

  template <typename T1, typename F1> T1 list_rec(T1 f, F1 &&f0) const {
    return this->template list_rect<T1>(std::move(f), f0);
  }

  List<A> tl() const {
    if (std::holds_alternative<typename List<A>::Nil>(this->v())) {
      return List<A>::nil();
    } else {
      const auto &[_, ls] = std::get<typename List<A>::Cons>(this->v());
      return *ls;
    }
  }

  A hd(A x) const {
    if (std::holds_alternative<typename List<A>::Nil>(this->v())) {
      return x;
    } else {
      const auto &[y, _] = std::get<typename List<A>::Cons>(this->v());
      return y;
    }
  }

  A last(A x) const {
    if (std::holds_alternative<typename List<A>::Nil>(this->v())) {
      return x;
    } else {
      const auto &[y, ls] = std::get<typename List<A>::Cons>(this->v());
      return ls->last(y);
    }
  }

  List<A> app(List<A> l2) const {
    if (std::holds_alternative<typename List<A>::Nil>(this->v())) {
      return l2;
    } else {
      const auto &[x, l3] = std::get<typename List<A>::Cons>(this->v());
      return List<A>::cons(x, l3->app(std::move(l2)));
    }
  }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const A &>
  List<T1> map(F0 &&f) const {
    if (std::holds_alternative<typename List<A>::Nil>(this->v())) {
      return List<T1>::nil();
    } else {
      const auto &[x, l_] = std::get<typename List<A>::Cons>(this->v());
      return List<T1>::cons(f(x), l_->template map<T1>(f));
    }
  }

  static const List<uint64_t> &mytest() {
    static const List<uint64_t> v =
        List<uint64_t>::cons(
            UINT64_C(3),
            List<uint64_t>::cons(
                UINT64_C(1),
                List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())))
            .app(List<uint64_t>::cons(
            UINT64_C(8),
            List<uint64_t>::cons(
                UINT64_C(3),
                List<uint64_t>::cons(
                    UINT64_C(7),
                    List<uint64_t>::cons(UINT64_C(9),
                                         List<uint64_t>::nil())))));
    return v;
  }
};
