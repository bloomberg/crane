#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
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

struct LoopifyNumericSequences {
  static uint64_t collatz_length_fuel(uint64_t fuel, uint64_t n);
  static uint64_t collatz_length(uint64_t n);
  static List<uint64_t> collatz_sequence_fuel(uint64_t fuel, uint64_t n);
  static List<uint64_t> collatz_sequence(uint64_t n);
  static uint64_t tribonacci_fuel(uint64_t fuel, uint64_t n);
  static uint64_t tribonacci(uint64_t n);
  static uint64_t staircase_fuel(uint64_t fuel, uint64_t n);
  static uint64_t staircase(uint64_t n);

  template <typename F1>
  static uint64_t church(uint64_t n, F1 &&f, uint64_t x) {
    // Tail recursion as a loop.
    while (n != 0) {
      x = f(x);
      --n;
    }
    return x;
  }

  static uint64_t digitsum_fuel(uint64_t fuel, uint64_t n);
  static uint64_t digitsum(uint64_t n);
  static uint64_t dec_to_bin_fuel(uint64_t fuel, uint64_t n);
  static uint64_t dec_to_bin(uint64_t n);
  static uint64_t alternate_sum(bool sign, uint64_t acc,
                                const List<uint64_t> &l);
  static uint64_t sum_divisors_aux(uint64_t n, uint64_t d);
  static uint64_t sum_divisors(uint64_t n);
};
