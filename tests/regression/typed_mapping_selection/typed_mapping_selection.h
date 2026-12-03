#pragma once
/// @file
/// Typed mappings are selected by import.
///
/// `MappingA` and `MappingB` map the type `Pixel` and the operation `brighten`
/// differently. Importing only one selects it; importing both is an ambiguity
/// that names both instances, whatever their priorities; importing neither
/// leaves `Pixel` unmapped. The checks run while TypedMappingSelection.vo is
/// built; the extraction at the end does not use the mappings (they are not
/// lowered yet).

#include <cstdint>

struct Sample {
  static constexpr uint64_t answer = 42;
};
