#pragma once
/// @file

#include "obj.h"
#include <concepts>
#include <cstdint>
#include <utility>

struct Bool {
  static bool eqb(bool b1, bool b2);
};

template <typename I>
concept EqType = requires {
  typename I::carrier;
  {
    I::eqb(std::declval<typename I::carrier>(),
           std::declval<typename I::carrier>())
  } -> std::convertible_to<bool>;
};

struct CanonStruct {
  using carrier = crane::obj;

  struct nat_eqType {
    using carrier = uint64_t;

    static constexpr bool eqb(uint64_t n, uint64_t m) { return n == m; }
  };

  static_assert(EqType<nat_eqType>);

  struct bool_eqType {
    using carrier = bool;

    static constexpr bool eqb(bool b1, bool b2) { return Bool::eqb(b1, b2); }
  };

  static_assert(EqType<bool_eqType>);

  template <EqType EqTypeI>
  static bool same(const typename EqTypeI::carrier &x,
                   const typename EqTypeI::carrier &y) {
    return EqTypeI::eqb(x, y);
  }

  static inline const bool test_nat =
      same<nat_eqType>(UINT64_C(3), UINT64_C(5));
  static inline const bool test_bool = same<bool_eqType>(true, false);
};
