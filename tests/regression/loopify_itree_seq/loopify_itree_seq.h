#pragma once
/// @file

#include "crane_fn.h"
#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename A> struct List;

struct LoopifyItreeSeq {
  /// Tail-recursive countdown using erased ITree. In sequential mode, itree is
  /// erased so this becomes a plain tail-recursive C++ function. Loopify should
  /// convert it to a while loop.
  static uint64_t count_down(uint64_t n);
  /// Sum 1..n via tail recursion with accumulator.
  static uint64_t sum_to(uint64_t n);
  /// Non-tail recursive: build a list counting down from n.
  static List<uint64_t> countdown_list(uint64_t n);
  /// Cofixpoint returning an erased ITree. In sequential mode, Tau is erased,
  /// so this becomes a plain tail-recursive C++ function:
  /// `delay_ret(n, v) { if (n==0) return v; else return delay_ret(n-1, v); }`.
  /// Since itree is custom-extracted, `cofix_wrap` does not fire and there is
  /// no
  /// `lazy_` wrapper — the function is loopified normally as tail recursion.
  static uint64_t delay_ret(uint64_t n, uint64_t v);
  /// Infinite loop — a program that runs forever, like a game or server.
  /// Since Tau is erased in sequential mode, this should become
  /// `void spin() { while (true) {} }`.
  static void spin();
  /// Infinite loop with evolving state. Should become
  /// `void forever(n) { while (true) { n = n + 1; } }`.
  static void forever(uint64_t n);
  static uint64_t test_count_5();
  static uint64_t test_sum_10();
  static List<uint64_t> test_clist_4();
  static uint64_t test_delay();
};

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
};
