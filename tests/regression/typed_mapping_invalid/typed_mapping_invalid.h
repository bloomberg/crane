#pragma once
/// @file
/// Invalid typed mapping descriptors.  Each module
/// declares one invalid instance and checks that resolving it fails with a
/// focused diagnostic; the instance is active only inside its module.  The
/// checks run while TypedMappingInvalid.vo is built; the extraction at the
/// end does not use the mappings.

#include <cstdint>

struct Sample {
  static constexpr uint64_t answer = 42;
};
