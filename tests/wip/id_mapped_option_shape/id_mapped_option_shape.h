#pragma once
/// @file
/// Crane bug, found by Ephyra round 31: an `option` mapped to
/// `std::optional` (Mapping.Std) passed through `id`, which is declared at
/// `crane::obj`.  The value is built at the canonical erased shape,
/// <tt>std::make_optional\<crane::obj\>(\.\.\.)</tt>, and read back with a
/// strict
/// `crane::any_cast<std::optional<uint64_t>>`: `bad_any_cast` at run time.
/// Expected: `m = 4`.  Present at 081553f85.

#include <cstdint>
#include <memory>
#include <optional>

struct Datatypes {
  template <typename T1> static T1 id(T1 x);
};

struct IdMappedOptionShape {
  static uint64_t fo(std::optional<uint64_t> o);
  static inline const uint64_t m =
      fo(Datatypes::template id<std::optional<uint64_t>>(
          std::make_optional<uint64_t>(UINT64_C(4))));
};

template <typename T1> T1 Datatypes::id(T1 x) { return x; }
