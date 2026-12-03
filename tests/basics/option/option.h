#pragma once
/// @file
/// Test extraction of option type to std::optional.

#include "fn.h"
#include <cstdint>
#include <memory>
#include <optional>

struct Option {
  static inline const std::optional<uint64_t> some_val =
      std::make_optional<uint64_t>(UINT64_C(5));
  static inline const std::optional<uint64_t> none_val =
      std::optional<uint64_t>();
  static uint64_t get_or_default(std::optional<uint64_t> o, uint64_t default_);
  static inline const std::optional<std::optional<uint64_t>> nested_some =
      std::make_optional<std::optional<uint64_t>>(
          std::make_optional<uint64_t>(UINT64_C(3)));
  static inline const std::optional<std::optional<uint64_t>> nested_none =
      std::make_optional<std::optional<uint64_t>>(std::optional<uint64_t>());
  static std::optional<uint64_t> safe_pred(uint64_t n);
  static std::optional<uint64_t> chain_options(std::optional<uint64_t> o1,
                                               std::optional<uint64_t> o2);

  template <typename A, typename B>
  static std::optional<B> apply_if_some(const std::optional<crane::fn<B(A)>> &f,
                                        const A &x) {
    if (f.has_value()) {
      const crane::fn<B(A)> &g = *f;
      return std::make_optional<B>(g(x));
    }
    return std::optional<B>();
  }

  static inline const uint64_t test_some = get_or_default(some_val, 0);
  static inline const uint64_t test_none = get_or_default(none_val, 0);
  static inline const std::optional<uint64_t> test_pred_zero = safe_pred(0);
  static inline const std::optional<uint64_t> test_pred_five = safe_pred(5);
};
