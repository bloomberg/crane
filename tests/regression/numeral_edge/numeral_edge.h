#pragma once
/// @file
/// Edge cases for numeral folding.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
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
};

struct NumeralEdge {
  /// 1. Zero
  static constexpr uint64_t nat_zero = 0;
  static constexpr unsigned int n_zero = 0;
  static constexpr int64_t z_zero = 0;
  /// 2. Small values
  static constexpr uint64_t nat_one = 1;
  static constexpr uint64_t nat_ten = 10;
  static constexpr int64_t z_neg = -5;
  static constexpr int64_t z_neg_one = -1;
  /// 3. Moderate values
  static constexpr uint64_t nat_hundred = 100;
  static constexpr int64_t z_thousand = 1000;
  static constexpr unsigned int n_large = 65535;
  /// 4. Powers of 2
  static constexpr uint64_t nat_pow2_8 = 256;
  static constexpr uint64_t nat_pow2_16 = 65536;
  static constexpr int64_t z_pow2_30 = 1073741824;
  /// 5. Numerals in arithmetic expressions
  static inline const uint64_t add_numerals = 300;
  static inline const int64_t mul_numerals = 200;
  static inline const int64_t sub_numerals = 99;
  /// 6. Numeral as function argument
  static uint64_t take_nat(uint64_t n);
  static inline const uint64_t test_arg = take_nat(42);
  /// 7. Numeral in list
  static inline const List<uint64_t> nat_list = List<uint64_t>::of({1, 2, 3});
  /// 8. Numeral in option
  static inline const std::optional<uint64_t> some_nat =
      std::make_optional<uint64_t>(UINT64_C(99));
  /// 9. Numeral in pair
  static inline const std::pair<uint64_t, uint64_t> nat_pair =
      std::make_pair(UINT64_C(10), UINT64_C(20));
  /// 10. Numeral in match
  static uint64_t classify(uint64_t n);
  /// 11. Comparison with numeral
  static bool is_big(uint64_t n);
  /// 12. Multiple Z values in one function
  static inline const int64_t z_arith =
      static_cast<int64_t>(10 + static_cast<uint64_t>(INT64_C(21)));
  /// 13. Negative Z in a pair
  static inline const std::pair<int64_t, int64_t> z_pair =
      std::make_pair(INT64_C(-42), INT64_C(42));
  /// 14. N conversion
  static inline const uint64_t n_to_nat_test = static_cast<uint64_t>(255u);
};
