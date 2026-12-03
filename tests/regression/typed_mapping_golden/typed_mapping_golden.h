#pragma once
/// @file
/// Typed mappings written with the descriptor library's constructors and
/// records only. The file is documentation: each instance spells out every
/// choice, with no helper functions.
///
/// - `Color`: an enumeration mapped to a C++ enum, with an algebraic interface
/// (how each constructor is built and tested).
/// - `Buffer A`: a parametric mutable buffer mapped to `std::vector<A>`, with a
/// read span and a writable span.
/// - `Handle`: an identity handle mapped to a raw pointer, owned by an external
/// allocator.
/// - `buffer_set`, `buffer_length`: operations on `Buffer A`.
///
/// The checks below resolve, decode and validate each mapping while
/// TypedMappingGolden.vo is built; the extraction at the end does not use the
/// mappings (they are not lowered yet).

#include <cstdint>

struct Sample {
  static constexpr uint64_t answer = 42;
};
