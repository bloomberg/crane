#pragma once
/// @file
/// Crane bug: an instance binder that occurs only in the instance's
/// constraints, not in its class arguments, is dropped from the template
/// header.  ``via {A B C} `{Conv A B} `{Conv B C} : Sz (A * C)`` mentions `B`
/// only in its two constraints.  The template header is built from the
/// variables of the class arguments, renumbered densely, so it declares
/// `T1, T2` for `A` and `C`; the constraints and the body still use the
/// original numbering, and name `T3`: "use of undeclared identifier
/// 'T3'".

#include <concepts>
#include <cstdint>
#include <utility>

/// Implementation of `NAxiomsSig` by `nat`
struct Nat {};

template <typename I, typename A>
concept Sz = requires {
  { I::sz(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};
template <typename I, typename A, typename B>
concept Conv = requires {
  { I::conv(std::declval<A>()) } -> std::convertible_to<B>;
};

struct InstanceConstraintOnlyBinder {
  struct natBool {
    constexpr static bool conv(uint64_t n) { return n == 0; }
  };

  static_assert(Conv<natBool, uint64_t, bool>);

  struct boolNat {
    constexpr static uint64_t conv(bool b) {
      if (b) {
        return 1;
      }
      return 0;
    }
  };

  static_assert(Conv<boolNat, bool, uint64_t>);

  template <typename _tcI0, typename _tcI1, typename T1, typename T2,
            typename T3>
    requires Conv<_tcI0, T1, T2> && Conv<_tcI1, T2, T3>
  struct via {
    static uint64_t sz(std::pair<T1, T3>) { return 1; }
  };

  static inline const uint64_t result =
      via<natBool, boolNat, uint64_t, bool, uint64_t>::sz(
          std::make_pair(UINT64_C(0), UINT64_C(0)));
};
