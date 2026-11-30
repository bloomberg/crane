#pragma once
/// @file
/// Crane bug: a module-level alias for a sum of Crane's own event types,
/// `Definition bigE := ioE +' envE +' clockE`, does not compile.  The event
/// types print as nothing, so the alias over their sum is emitted as
/// <tt>using E = Sum1 \<\< crane::obj \>, \.\.\.\></tt>: "use of class template
/// 'Sum1'
/// requires template arguments".  Crane's own tests of such sums declare
/// `Crane Extract Skip` on the alias; Crane should skip or erase it
/// itself.

#include <cstdint>

struct EventSumAlias {
  static uint64_t go();
};
