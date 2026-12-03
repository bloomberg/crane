#pragma once
/// @file
/// Crane bug, found by Ephyra round 31: an `option` mapped to `std::optional`
/// (Mapping.Std) passed through `id`, which is declared at `crane::obj`. The
/// value is built at the canonical erased shape,
/// `std::make_optional<crane::obj>(...)`, and read back with a strict
/// `crane::any_cast<std::optional<uint64_t>>`: `bad_any_cast` at run time.
/// Expected: `m = 4`. Present at 081553f85.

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
