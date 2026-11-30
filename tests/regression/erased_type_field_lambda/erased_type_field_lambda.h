#pragma once
/// @file

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include "small_vector.h"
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

  uint64_t length() const {
    const List<A> *_self = this;

    // Explicit stack replaces the non-tail recursion of length: _call frames
    // are pending calls, _after frames resume a caller.
    struct _call {
      const List<A> *_self;
    };

    struct _after_length_in_Cons {};

    using _frame = std::variant<_call, _after_length_in_Cons>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<A> *_self = _f._self;
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = 0;
        } else {
          const auto &[_, a1] = std::get<typename List<A>::Cons>(_sv.v());
          _stack.emplace_back(_after_length_in_Cons{});
          _stack.emplace_back(_call{crane_raw(a1)});
        }
      } else {
        auto _f = std::move(std::get<_after_length_in_Cons>(_popped));
        _stack.pop_back();
        _result = (_result + 1);
      }
    }
    return _result;
  }
};

/// A record with a `Type` field erases its dependent fields to `std::any`, so
/// `pairs` is declared `List<pair<std::any,
/// std::function<uint64_t(std::any)>>>`.
/// The producers are not erased to match: each element is built as a
/// `pair<uint64_t, <concrete lambda>>`, which does not convert, and the lambda
/// body adds to a `std::any` besides.
struct ErasedTypeFieldLambda {
  struct slot {
    List<std::pair<crane::obj, crane::fn<uint64_t(crane::obj)>>> pairs;
  };

  using sty = crane::obj;
  static uint64_t weigh(const slot &s);
  static inline const List<slot> slots = List<slot>::cons(
      slot{List<std::pair<crane::obj, crane::fn<uint64_t(crane::obj)>>>::cons(
          std::make_pair(
              UINT64_C(1),
              crane_erase_fn<uint64_t>(
                  [](const auto &x) { return crane::any_cast<uint64_t>(x); })),
          List<std::pair<crane::obj, crane::fn<uint64_t(crane::obj)>>>::cons(
              std::make_pair(
                  UINT64_C(2), crane_erase_fn<uint64_t>([](const auto &x) {
                    return crane::any_cast<uint64_t>(x) * UINT64_C(10);
                  })),
              List<std::pair<crane::obj,
                             crane::fn<uint64_t(crane::obj)>>>::nil()))},
      List<slot>::cons(
          slot{List<std::pair<crane::obj,
                              crane::fn<uint64_t(crane::obj)>>>::cons(
              std::make_pair(
                  List<uint64_t>::cons(
                      UINT64_C(1),
                      List<uint64_t>::cons(
                          UINT64_C(2), List<uint64_t>::cons(
                                           UINT64_C(3),
                                           List<uint64_t>::nil()))),
                  crane_erase_fn<uint64_t>(
                      [](const List<uint64_t> &_x) { return _x.length(); })),
              List<std::pair<crane::obj,
                             crane::fn<uint64_t(crane::obj)>>>::nil())},
          List<slot>::nil()));
  static inline const uint64_t run = slots.template fold_left<uint64_t>(
      [](uint64_t a, const slot &s) { return a + weigh(s); },
      UINT64_C(0));
};
