#pragma once
/// @file
/// Of several typed mappings that apply, the most specific is chosen.
///
/// `cell_any` maps every `cell A B`; `cell_bool` only `cell bool B` and
/// `cell_nat` only `cell A nat`.  `cell_bool`'s pattern is an instance of
/// `cell_any`'s (and not conversely), so it is chosen for `cell bool unit`;
/// for `cell bool nat` both `cell_bool` and `cell_nat` apply and neither
/// is an instance of the other: an ambiguity naming the three.  The checks
/// run while TypedMappingSpecificity.vo is built; the extraction at the
/// end does not use the mappings (tests/regression/st_bool_arrays extracts
/// two mappings of one head, ST arrays of `nat` and of `bool`, in one
/// unit).

#include <cstdint>

struct Sample {
  static constexpr uint64_t answer = 42;
};
