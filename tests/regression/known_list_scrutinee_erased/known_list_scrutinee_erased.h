#pragma once
/// @file

#include <cstdint>
#include <memory>
#include <optional>

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane: a generated program, shrunk by ephyra and reduced by hand.
///
/// Matching a literal `None` with a nested pattern: the known outer cons is
/// simplified away and the tail is matched as `List<uint64_t>::nil()` while the
/// alternative test names `List<std::optional<crane::obj>>::Nil`: the element
/// type of the literal was lost, and `std::holds_alternative` does not compile.
struct KnownListScrutineeErased {
  static inline const std::optional<uint64_t> t =
      std::make_optional<uint64_t>(UINT64_C(5));
};
