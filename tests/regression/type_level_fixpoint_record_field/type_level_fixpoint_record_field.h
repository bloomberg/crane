#pragma once
/// @file

#include "obj.h"
#include <cstdint>
#include <utility>

/// A record field whose type is a \`Type\`-valued \`Fixpoint\` applied to a
/// literal (\`ty 2\`, i.e. a nested pair) is erased, so projecting it must not
/// inherit the enclosing definition's return type as a cast target.
struct TypeLevelFixpointRecordField {
  using ty = crane::obj;

  struct holder {
    uint64_t lvl;
    std::pair<std::pair<uint64_t, uint64_t>, std::pair<uint64_t, uint64_t>> val;
  };

  static inline const uint64_t go =
      std::make_pair(std::make_pair(UINT64_C(1), UINT64_C(2)),
                     std::make_pair(UINT64_C(3), UINT64_C(4)))
          .first.first;
};
