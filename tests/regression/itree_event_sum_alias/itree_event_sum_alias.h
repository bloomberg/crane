#pragma once
/// @file
/// Regression, found moving qedb's driver into Rocq: a named sum of mapped
/// event families (each an `event_family` mapping, so its C++ type is empty),
/// `Definition bothE := aE +' bE`, extracted to the invalid alias
/// `using bothE = Sum1<, , X>`; qedb worked around it with `Crane Extract Skip`
/// on the alias. An event family has no C++ type, so an alias mentioning one is
/// now not written, as an alias of a skipped type is not; `m = 1`.

#include <cstdint>

struct ItreeEventSumAlias {
  static constexpr uint64_t m = 1;
  static uint64_t uses();
};
