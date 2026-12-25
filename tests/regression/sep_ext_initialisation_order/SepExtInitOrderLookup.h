#pragma once
/// @file
/// Functions reading another file's values, only in their bodies; see
/// `SepExtInitialisationOrder`.

#include <cstdint>

#include "Datatypes.h"

namespace SepExtInitOrderLookup {
uint64_t sum(const Datatypes::List<uint64_t> &l, uint64_t n);
uint64_t total(uint64_t n);
uint64_t late_total(uint64_t n);
} // namespace SepExtInitOrderLookup
