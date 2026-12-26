#pragma once
/// @file
/// Found by cranefuzz (round 49, FZ_X=0 modes, seeds 49010 and 49011). A local
/// fixpoint whose result is `(nat -> bool) -> nat -> bool`, applied to fewer
/// arguments than it takes and passed to `twice (fun f => f)` inside another
/// `twice` at `nat -> bool`. The C++ was right, but the typed-fit check under
/// CRANE_CHECK_IR failed with "argument, regroup": the IIFE holding the
/// fixpoint was typed at its Core type, flattened to
/// `fn(fn(nat)->bool, nat)->bool`, while what it returns is the closure over
/// the remaining parameters grouped as the curried slot,
/// `fn(fn(nat)->bool)->fn(nat)->bool`. Expected: extracts; `t = 1`.

#include "crane_fn.h"
#include <atomic>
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
};

struct LocalFixFunctionResultNestedTwiceTypedFit {
  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A> &&
             std::is_invocable_r_v<A, F &, const A &>
  static A twice(F &&f, const A &x) {
    return f(f(x));
  }

  static inline const uint64_t t = []() -> uint64_t {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto twice_1 =
        crane::immortal(twice<crane::fn<bool(uint64_t)>>(
            twice<
                crane::fn<crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)>>(
                [](crane::fn<
                    crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)> f) {
                  return f;
                },
                [&]() {
                  auto go = [=](List<uint64_t> l, crane::fn<bool(uint64_t)> x,
                                uint64_t x0) -> bool {
                    List<uint64_t> cur_l = std::move(l);
                    while (auto *c = std::get_if<List<uint64_t>::Cons>(
                               &cur_l.v_mut())) {
                      const auto &[_, r] = *c;
                      cur_l = List<uint64_t>(*r);
                    }
                    return x(x0);
                  };
                  return [=](crane::fn<bool(uint64_t)> _pa0) {
                    return [=](uint64_t _pa1) {
                      return go(List<uint64_t>::nil(), _pa0, _pa1);
                    };
                  };
                }()),
            [](uint64_t) { return true; }));
    if (twice_1(UINT64_C(5))) {
      return 1;
    } else {
      return 2;
    }
  }();
};
