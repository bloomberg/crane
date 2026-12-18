#pragma once
/// @file
/// Crane bug: a value whose type is a type-level fixpoint (`curried`) is
/// extracted as crane::obj and then called directly; the C++ fails with "type
/// 'curried\<R\>' (aka 'crane::obj') does not provide a call operator".
/// Expected: `use = 3`.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <functional>
#include <memory>
#include <stdexcept>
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
    requires crane_convertible<A, const U &>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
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
};

struct TypeFixpointCurriedCall {
  template <typename R = void> using curried = crane::obj;
  using args = crane::obj;

  template <typename R>
  static R uncurry(const List<bool> &ts, curried<R> r, args x) {
    if (std::holds_alternative<List<bool>::Nil>(ts.v())) {
      return crane_any_cast<R>(std::move(r));
    }
    const auto &[_, ts_] = std::get<List<bool>::Cons>(ts.v());
    return uncurry<R>(
        *ts_, crane::any_cast<crane::fn<crane::obj(crane::obj)>>(std::move(r))(
                  crane::any_cast<std::pair<crane::obj, crane::obj>>(x).first),
        crane::any_cast<std::pair<crane::obj, crane::obj>>(x).second);
  }

  static inline const uint64_t use = uncurry<uint64_t>(
      List<bool>::cons(true, List<bool>::cons(true, List<bool>::nil())),
      crane_erase_fn(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; }),
      std::make_pair(crane::obj(UINT64_C(1)),
                     crane::obj(std::make_pair(crane::obj(UINT64_C(2)),
                                               crane::obj(std::monostate{})))));
};
