#pragma once

#include <crane_itree.h>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>

enum class Refs;
enum class Refs { BUILD_REFS };
/// The loop h allocates a reference from acc that nothing reads.
uint64_t st_1();

struct STDeadRefLoopParam {
  /// st_1 run in C++: 53.
  static inline const uint64_t result = st_1();
};
