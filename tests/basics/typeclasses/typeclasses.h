#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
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

template <typename I, typename A>
concept Numeric = requires {
  { I::to_nat(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};
template <typename I, typename A>
concept Eq = requires {
  { I::eqb(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<bool>;
};
template <typename I, typename A>
concept Ord = requires {
  { I::leb(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<bool>;
};

struct Typeclasses {
  struct numNat {
    constexpr static uint64_t to_nat(uint64_t n) { return n; }
  };

  static_assert(Numeric<numNat, uint64_t>);

  struct numBool {
    constexpr static uint64_t to_nat(bool b) {
      if (b) {
        return 1;
      }
      return 0;
    }
  };

  static_assert(Numeric<numBool, bool>);

  template <typename NumericI, typename T1>
    requires Numeric<NumericI, T1>
  struct numOption {
    static uint64_t to_nat(std::optional<T1> o) {
      if (o.has_value()) {
        const T1 &x = *o;
        return NumericI::to_nat(x) + 1;
      }
      return 0;
    }
  };

  template <typename NumericI, typename T1>
    requires Numeric<NumericI, T1>
  struct numList {
    static uint64_t to_nat(List<T1> a0) {
      auto sum_impl = [&](auto &_self_sum, const List<T1> &l) -> uint64_t {
        if (std::holds_alternative<typename List<T1>::Nil>(l.v())) {
          return 0;
        } else {
          const auto &[x, rest] = std::get<typename List<T1>::Cons>(l.v());
          return NumericI::to_nat(x) + _self_sum(_self_sum, *rest);
        }
      };
      return sum_impl(sum_impl, a0);
    }
  };

  template <typename NumericI, typename A>
    requires Numeric<NumericI, A>
  static uint64_t numeric_sum(const List<A> &l) {
    return numList<NumericI, A>::to_nat(l);
  }

  template <typename NumericI, typename A>
    requires Numeric<NumericI, A>
  static uint64_t numeric_double(const A &x) {
    return NumericI::to_nat(x) + NumericI::to_nat(x);
  }

  struct eqNat {
    constexpr static bool eqb(uint64_t a0, uint64_t a1) { return a0 == a1; }
  };

  static_assert(Eq<eqNat, uint64_t>);

  struct ordNat {
    constexpr static bool leb(uint64_t a0, uint64_t a1) { return a0 <= a1; }
  };

  static_assert(Ord<ordNat, uint64_t>);

  template <typename OrdI, typename EqI, typename A>
    requires Ord<OrdI, A> && Eq<EqI, A>
  static std::pair<A, A> sort_pair(const A &x, const A &y) {
    return OrdI::leb(x, y) ? std::make_pair(x, y) : std::make_pair(y, x);
  }

  template <typename OrdI, typename EqI, typename A>
    requires Ord<OrdI, A> && Eq<EqI, A>
  static A min_of(A x, A y) {
    if (OrdI::leb(x, y)) {
      return x;
    }
    return y;
  }

  template <typename OrdI, typename EqI, typename A>
    requires Ord<OrdI, A> && Eq<EqI, A>
  static A max_of(A x, A y) {
    if (OrdI::leb(x, y)) {
      return y;
    }
    return x;
  }

  template <typename EqI, typename NumericI, typename A>
    requires Eq<EqI, A> && Numeric<NumericI, A>
  static uint64_t describe(const A &x, const A &y) {
    if (EqI::eqb(x, y)) {
      return NumericI::to_nat(x);
    }
    return NumericI::to_nat(x) + NumericI::to_nat(y);
  }

  static inline const uint64_t test_nat = numNat::to_nat(UINT64_C(42));
  static inline const uint64_t test_bool_true = numBool::to_nat(true);
  static inline const uint64_t test_bool_false = numBool::to_nat(false);
  static inline const uint64_t test_option_some =
      numOption<numNat, uint64_t>::to_nat(
          std::make_optional<uint64_t>(UINT64_C(5)));
  static inline const uint64_t test_option_none =
      numOption<numNat, uint64_t>::to_nat(std::optional<uint64_t>());
  static inline const uint64_t test_list =
      numList<numNat, uint64_t>::to_nat(List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(
              UINT64_C(2),
              List<uint64_t>::cons(
                  UINT64_C(3),
                  List<uint64_t>::cons(UINT64_C(4), List<uint64_t>::nil())))));
  static inline const uint64_t test_sum =
      numeric_sum<numNat, uint64_t>(List<uint64_t>::cons(
          UINT64_C(10),
          List<uint64_t>::cons(
              UINT64_C(20),
              List<uint64_t>::cons(UINT64_C(30), List<uint64_t>::nil()))));
  static inline const uint64_t test_double =
      numeric_double<numNat, uint64_t>(UINT64_C(7));
  static inline const std::pair<uint64_t, uint64_t> test_sort_pair =
      sort_pair<ordNat, eqNat, uint64_t>(UINT64_C(5), UINT64_C(3));
  static inline const uint64_t test_min =
      min_of<ordNat, eqNat, uint64_t>(UINT64_C(8), UINT64_C(3));
  static inline const uint64_t test_max =
      max_of<ordNat, eqNat, uint64_t>(UINT64_C(8), UINT64_C(3));
  static inline const uint64_t test_describe_eq =
      describe<eqNat, numNat, uint64_t>(UINT64_C(5), UINT64_C(5));
  static inline const uint64_t test_describe_ne =
      describe<eqNat, numNat, uint64_t>(UINT64_C(3), UINT64_C(7));
};
