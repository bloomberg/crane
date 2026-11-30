#pragma once
/// @file
/// Stress test for numeral folding.
///
/// Targets:
/// - numerals inside constructors (not standalone)
/// - numerals in records
/// - numerals inside fixpoints
/// - numerals inside pattern matching
/// - negative Z in complex expressions
/// - numeral used as match scrutinee

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename A> struct List;

/// Every definitions and early properties about binary integers
/// are placed in a module `Z` for qualification purpose.
struct Z {};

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

struct NumeralStress {
  /// 1. Numeral inside option
  static inline const std::optional<uint64_t> opt_100 =
      std::make_optional<uint64_t>(UINT64_C(100));
  static inline const std::optional<int64_t> opt_neg =
      std::make_optional<int64_t>(INT64_C(-50));
  /// 2. Numeral in a pair
  static inline const std::pair<uint64_t, int64_t> pair_nums =
      std::make_pair(UINT64_C(42), INT64_C(-7));
  /// 3. Numeral in a list
  static inline const List<int64_t> z_list = List<int64_t>::cons(
      INT64_C(1), List<int64_t>::cons(
                      INT64_C(-2),
                      List<int64_t>::cons(INT64_C(3), List<int64_t>::nil())));
  /// 4. Numeral as argument to Nat.add
  static inline const uint64_t add_big = 3000;
  /// 5. Numeral in match scrutinee
  static constexpr uint64_t match_numeral = 1;
  /// 6. Numeral inside a fixpoint
  static uint64_t count_from(uint64_t n, uint64_t target);
  static inline const uint64_t test_count =
      count_from(UINT64_C(100), UINT64_C(50));
  /// 7. Z arithmetic with literals
  static inline const int64_t z_complex =
      static_cast<int64_t>(static_cast<uint64_t>(INT64_C(20000)) +
                           static_cast<uint64_t>(INT64_C(25)));

  /// 8. Multiple numerals in one record
  struct point {
    uint64_t px;
    uint64_t py;
  };

  static inline const point origin = point{UINT64_C(0), UINT64_C(0)};
  static inline const point far_point = point{UINT64_C(999), UINT64_C(888)};
  /// 9. Numeral in boolean expression
  static bool check_range(uint64_t n);
  static inline const bool test_range = check_range(UINT64_C(50));
  /// 10. Mixed nat and Z in one function
  static int64_t mixed_arith(uint64_t n);
  static inline const int64_t test_mixed = mixed_arith(UINT64_C(42));
};
