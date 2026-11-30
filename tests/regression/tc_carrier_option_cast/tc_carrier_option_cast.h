#pragma once
/// @file
/// A typeclass with a `Type`-valued carrier field, instantiated at a mapped
/// type (`option nat`).  The instance method casts a value that is already
/// concrete, and binds the payload at the erased element type:
///
/// {v
/// no viable conversion from 'std::any' to 'const uint64_t'
/// v}

#include "obj.h"
#include <concepts>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>

template <typename I>
concept Box = requires {
  typename I::carrier;
  {
    I::wrap(std::declval<uint64_t>())
  } -> std::convertible_to<typename I::carrier>;
  {
    I::peek(std::declval<typename I::carrier>())
  } -> std::convertible_to<uint64_t>;
};

struct TcCarrierOptionCast {
  using carrier = crane::obj;

  struct OptBox {
    using carrier = std::optional<uint64_t>;

    constexpr static std::optional<uint64_t> wrap(uint64_t n) {
      return std::make_optional<uint64_t>(n);
    }

    constexpr static uint64_t peek(std::optional<uint64_t> o) {
      if (o.has_value()) {
        const uint64_t &n = *o;
        return n;
      } else {
        return 0;
      }
    }
  };

  static_assert(Box<OptBox>);
  static uint64_t test(uint64_t n);
};
