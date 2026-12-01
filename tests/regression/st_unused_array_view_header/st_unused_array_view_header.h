#pragma once
/// @file
/// Regression (Ephyra round 37): a function whose array parameter it
/// never uses takes the array's read view, `std::span<const uint64_t>`,
/// while nothing else in the unit touches an array.  The header used to
/// leave out `<span>` (clang: no template named `span` in namespace
/// `std`); a parameter declared at a mapping's view now brings in the
/// mapping's headers.

#include <crane_itree.h>
#include <cstdint>
#include <memory>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <valarray>
#include <vector>

struct StUnusedArrayViewHeader {
  /// Reads @p p; `q` is not used.
  static uint64_t g1(const uint64_t *p, std::span<const uint64_t> _x0,
                     uint64_t i);
};
