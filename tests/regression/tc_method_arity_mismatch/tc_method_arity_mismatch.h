#pragma once
/// @file

#include <concepts>
#include <cstdint>
#include <utility>

/// A class method of type `A -> nat -> nat` whose instance is written as a
/// one-argument function returning a closure. The concept requires the
/// two-argument form but the instance emits the one-argument form returning a
/// lambda, so the `static_assert` on the concept fails.
template <typename I, typename A>
concept Mk = requires {
  {
    I::mkf(std::declval<A>(), std::declval<uint64_t>())
  } -> std::convertible_to<uint64_t>;
};

struct TcMethodArityMismatch {
  struct MkNat {
    static constexpr uint64_t mkf(uint64_t a, uint64_t a0) {
      return [&]() {
        uint64_t b = a + 1;
        return [=](uint64_t k) { return k + b; };
      }()(a0);
    }
  };

  static_assert(Mk<MkNat, uint64_t>);

  template <typename MkI>
    requires Mk<MkI, uint64_t>
  static constexpr uint64_t useit(uint64_t k) {
    return MkI::mkf(k, k);
  }

  static uint64_t run(uint64_t k);
};
