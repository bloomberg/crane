#pragma once
/// @file
/// A `let` binds an instance that takes another instance, and the body uses it
/// as a dictionary. A class is a C++ concept and an instance a struct, which no
/// variable holds, so each use names `dft_opt<dft_nat, uint64_t>` itself.
/// Expected: `t = 7`.

#include <concepts>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>

template <typename I, typename A>
concept Dft = requires {
  { I::ob(std::declval<A>()) } -> std::convertible_to<uint64_t>;
  { I::dft() } -> std::convertible_to<A>;
};

struct LetBoundParametricInstance {
  struct dft_nat {
    static constexpr uint64_t ob(uint64_t x) { return x + 1; }

    static constexpr uint64_t dft() { return 4; }
  };

  static_assert(Dft<dft_nat, uint64_t>);

  template <typename DftI, typename T1>
    requires Dft<DftI, T1>
  struct dft_opt {
    static uint64_t ob(std::optional<T1> o) {
      if (o.has_value()) {
        const T1 &x = *o;
        return DftI::ob(x);
      }
      return 0;
    }

    static std::optional<T1> dft() {
      return std::make_optional<T1>(DftI::dft());
    }
  };

  static uint64_t f(uint64_t n);
  static inline const uint64_t t = f(1);
};
