#pragma once
/// @file
/// Crane bug: `Set Crane Extraction File Comment` writes the comment into the
/// generated C++ with OCaml's delimiters, `(*Copyright Example Corp *)`, at
/// file scope: "expected ')'".  Any use of the option breaks every header
/// it writes.

#include <cstdint>

// Copyright Example Corp

struct FileCommentDelimiters {
  static constexpr uint64_t result = 3;
};
