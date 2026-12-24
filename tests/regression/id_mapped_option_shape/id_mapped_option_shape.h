#pragma once
/// @file
/// An `option nat` mapped to `std::optional` (Mapping.Std) passed through `id`,
/// declared at `crane::obj`, and read back at its own type. `m = 4`. Ephyra
/// round 31.

#include <cstdint>
#include <memory>
#include <optional>

struct Datatypes {
  template <typename A> static A id(A x);
};

struct IdMappedOptionShape {
  static uint64_t fo(std::optional<uint64_t> o);
  static inline const uint64_t m = fo(Datatypes::id<std::optional<uint64_t>>(
      std::make_optional<uint64_t>(UINT64_C(4))));
};

template <typename A> A Datatypes::id(A x) { return x; }
