#pragma once
/// @file
/// Crane bug: under Crane Separate Extraction, `ST.array_to_list a` calls the
/// library's `ST::array_to_list(std::span<const A>)` (now in `ST.h`) with
/// `std::move(a)`, the array's `std::shared_ptr<std::vector>` itself: "no
/// matching function for call to 'array_to_list'". Crane Extraction into one
/// file passes the read view `*a` and runs (12): the view of an argument is not
/// applied to a call into another file. Found by cranefuzz (round 48, FZ_SEP
/// FZ_ST FZ_ARRAYS mode, seed 48008: every case using array_to_list). Expected:
/// compiles; `t = 12`.

#include <cstdint>
#include <memory>
#include <vector>

#include "Datatypes.h"
#include "List.h"
#include "ST.h"

namespace SepExtStArrayViewArgument {
struct SepExtStArrayViewArgument {
  static const uint64_t &t() {
    static const uint64_t v = []() {
      std::shared_ptr<std::vector<uint64_t>> a =
          std::make_shared<std::vector<uint64_t>>(3, 4);
      Datatypes::List<uint64_t> l = ST::array_to_list<uint64_t>(*a);
      return List::fold_left<uint64_t, uint64_t>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          l,
          UINT64_C(0));
    }();
    return v;
  }
};
} // namespace SepExtStArrayViewArgument
