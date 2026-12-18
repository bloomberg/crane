#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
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

/// Two associated `Type` fields in one class. Each method must be given the
/// associated type it actually mentions: `AssocTypeTwoSwapped::mkx` returns
/// `AssocTypeTwoSwapped::X` and `AssocTypeTwoSwapped::xy` returns
/// `AssocTypeTwoSwapped::Y`, even though extraction sees the class's fields in
/// reverse declaration order.
template <typename I>
concept Two = requires {
  typename I::X;
  typename I::Y;
  { I::mkx(std::declval<uint64_t>()) } -> std::convertible_to<typename I::X>;
  {
    I::xy(std::declval<typename I::X>())
  } -> std::convertible_to<typename I::Y>;
  { I::ynat(std::declval<typename I::Y>()) } -> std::convertible_to<uint64_t>;
};

struct AssocTypeTwoSwapped {
  using X = crane::obj;
  using Y = crane::obj;

  struct TT {
    using X = std::pair<uint64_t, uint64_t>;
    using Y = List<uint64_t>;

    static constexpr std::pair<uint64_t, uint64_t> mkx(uint64_t n) {
      return std::make_pair(n, n);
    }

    static List<uint64_t> xy(std::pair<uint64_t, uint64_t> p) {
      return List<uint64_t>::cons(
          p.first, List<uint64_t>::cons(p.second, List<uint64_t>::nil()));
    }

    static uint64_t ynat(List<uint64_t> l) {
      return l.template fold_left<uint64_t>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          UINT64_C(0));
    }
  };

  static_assert(Two<TT>);

  template <Two TwoI> static constexpr uint64_t go(uint64_t n) {
    return TwoI::ynat(TwoI::xy(TwoI::mkx(n)));
  }

  static uint64_t run(uint64_t k);
};
