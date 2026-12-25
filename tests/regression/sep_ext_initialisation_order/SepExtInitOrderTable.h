#pragma once
/// @file
/// The values `SepExtInitOrderLookup`'s functions read; see
/// `SepExtInitialisationOrder`.

#include <cstdint>

#include "Datatypes.h"

namespace SepExtInitOrderTable {
[[gnu::used]] inline const Datatypes::List<uint64_t> table =
    Datatypes::List<uint64_t>::of({3, 4, 5});
extern const Datatypes::List<uint64_t> late;
} // namespace SepExtInitOrderTable
