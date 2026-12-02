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

/// Consolidated UNIQUE numeric algorithms - no basic arithmetic. Tests
/// loopification on number theory and recursive sequences.
struct LoopifyNumbers {
  static uint64_t factorial(uint64_t n);
  static uint64_t fib(uint64_t n);
  static uint64_t tribonacci_fuel(uint64_t fuel, uint64_t n);
  static uint64_t tribonacci(uint64_t n);
  static uint64_t gcd_fuel(uint64_t fuel, uint64_t a, uint64_t b);
  static uint64_t gcd(uint64_t a, uint64_t b);
  static uint64_t binomial(uint64_t n, uint64_t k);
  static uint64_t pascal(uint64_t row, uint64_t col);
  static uint64_t ackermann_fuel(uint64_t fuel, uint64_t m, uint64_t n);
  static uint64_t ack(uint64_t m, uint64_t n);
  static uint64_t collatz_length_fuel(uint64_t fuel, uint64_t n);
  static uint64_t collatz_length(uint64_t n);
  static uint64_t digitsum_fuel(uint64_t fuel, uint64_t n);
  static uint64_t digitsum(uint64_t n);
  static uint64_t dec_to_bin_fuel(uint64_t fuel, uint64_t n);
  static uint64_t dec_to_bin(uint64_t n);
  static uint64_t sum_to(uint64_t n);
  static uint64_t sum_squares(uint64_t n);
  static uint64_t alternating_sum(bool sign, uint64_t acc, uint64_t n);
  static uint64_t staircase_fuel(uint64_t fuel, uint64_t n);
  static uint64_t staircase(uint64_t n);

  /// `church n f x` applies function @p f to @p x exactly @p n times. Tests
  /// recursive higher-order function application.
  template <typename F1>
  static uint64_t church(uint64_t n, F1 &&f, uint64_t x) {
    // Tail recursion as a loop.
    while (n != 0) {
      x = f(x);
      --n;
    }
    return x;
  }

  /// `iterate_pred n` applies predecessor @p n times, starting from @p n. Tests
  /// church-style iteration with concrete function.
  static uint64_t iterate_pred(uint64_t n);

  /// `nest_apply n f x` nests function application: f(f(...f(x))). Similar to
  /// church but emphasizes nested call structure.
  template <typename F1>
  static uint64_t nest_apply(uint64_t n, F1 &&f, uint64_t x) {
    // Explicit stack for the non-tail recursion of nest_apply.
    struct _call {
      uint64_t n;
    };

    struct _after_nest_apply {};

    using _frame = std::variant<_call, _after_nest_apply>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{n});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [n] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (n == 0) {
          _result = x;
        } else {
          uint64_t n_ = n - 1;
          if (n_ == 0) {
            _result = f(x);
          } else {
            _stack.emplace_back(_after_nest_apply{});
            _stack.emplace_back(_call{n_});
          }
        }
      } else {
        _stack.pop_back();
        _result = f(_result);
      }
    }
    return _result;
  }

  /// `sum_while_positive n` sums numbers from @p n down to 0, but only positive
  /// ones. Tests conditional accumulation in recursion.
  static uint64_t sum_while_positive(uint64_t n);
  /// `count_down_by k n` counts down from @p n by steps of @p k. Tests
  /// recursion with non-standard step size.
  static uint64_t count_down_by_fuel(uint64_t fuel, uint64_t k, uint64_t n);
  static uint64_t count_down_by(uint64_t k, uint64_t n);
  /// `mixed_arith n` combines multiplication and addition in recursion.
  static uint64_t mixed_arith_fuel(uint64_t fuel, uint64_t n);
  static uint64_t mixed_arith(uint64_t n);
  /// `is_even n` checks if n is even (mutually recursive with is_odd).
  static bool is_even_fuel(uint64_t fuel, uint64_t n);
  /// `is_odd n` checks if n is odd (mutually recursive with is_even).
  static bool is_odd_fuel(uint64_t fuel, uint64_t n);
  static bool is_even(uint64_t n);
  static bool is_odd(uint64_t n);
  /// `power b e` computes b^e.
  static uint64_t power(uint64_t b, uint64_t e);
  /// `power_mod b e m` computes (b^e) mod m efficiently.
  static uint64_t power_mod_fuel(uint64_t fuel, uint64_t b, uint64_t e,
                                 uint64_t m);
  static uint64_t power_mod(uint64_t b, uint64_t e, uint64_t m);
  /// `sum_divisors n` sums all divisors of n (excluding n itself).
  static uint64_t sum_divisors_aux(uint64_t n, uint64_t k);
  static uint64_t sum_divisors(uint64_t n);
  /// `sum_odd_indices l` and `sum_even_indices l` are mutually recursive.
  /// sum_odd_indices adds elements at odd positions (0, 2, 4...).
  /// sum_even_indices processes even positions (1, 3, 5...) by calling
  /// sum_odd_indices.
  static uint64_t sum_odd_indices_fuel(uint64_t fuel, const List<uint64_t> &l);
  static uint64_t sum_even_indices_fuel(uint64_t fuel, const List<uint64_t> &l);
  static uint64_t sum_odd_indices(const List<uint64_t> &l);
  static uint64_t sum_even_indices(const List<uint64_t> &l);
  /// `collatz_list n` generates collatz sequence as a list.
  static List<uint64_t> collatz_list_fuel(uint64_t fuel, uint64_t n);
  static List<uint64_t> collatz_list(uint64_t n);
  /// `sum_divisible_by k n` sums all numbers from 1 to n divisible by k.
  static uint64_t sum_divisible_by(uint64_t k, uint64_t n);
};
