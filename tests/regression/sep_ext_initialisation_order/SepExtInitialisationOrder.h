#pragma once
/// @file
/// Which unit initialises a value, under `Crane Separate Extraction`.
///
/// `answer`'s initialiser calls `total`, whose body, in another unit's
/// implementation file, reads `table`, a value of a third. C++ does not order
/// the initialisation of different units, and this one is linked first: `table`
/// has to stay defined in its header, and this unit has to include that header,
/// though neither it nor `total`'s declaration names it. No initialiser reads
/// `late` or `answer`, so their own units define them and their headers declare
/// them `extern`; and `total`'s header does not include `table`'s, which only
/// the body names.

#include <cstdint>

#include "SepExtInitOrderTable.h"

namespace SepExtInitialisationOrder {
extern const uint64_t answer;
uint64_t on_demand(uint64_t n);
} // namespace SepExtInitialisationOrder
