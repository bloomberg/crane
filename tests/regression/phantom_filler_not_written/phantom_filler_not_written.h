#pragma once
/// @file
/// A recursive function generic over an event family `E'`, taking a mapped
/// value whose phantom type `S` the C++ type does not mention.  Neither
/// variable is spelled by the C++ type, so neither is a template parameter:
/// the self-call writes no type argument, and its value is read at the type
/// the declaration spells, the tree's result.  Once `S`'s filler (`void`),
/// written so that `E'` could be written after it, was read as the call's
/// instantiation of `S`, and the typed-fit check failed.

#include <cstdint>
#include <memory>
#include <variant>

struct PhantomFillerNotWritten {
  /// Counts @p n down in `E'`, passing the cell along.
  static uint64_t count_down(const std::shared_ptr<uint64_t> &c, uint64_t n);
  static uint64_t run_count(const std::shared_ptr<uint64_t> &c, uint64_t n);
};
