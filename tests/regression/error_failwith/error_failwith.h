#pragma once
/// @file
/// Crane bug: <tt>Monads\.Error\.failwith</tt> does not compile.  It is the
/// interaction trees' `throw` over `exceptE`, for which Crane has no
/// mapping, and the generated code is a call with no callee:
/// <tt>return \<T2, T3, T3\>(ExceptE\<T1\>::Throw_(e), \.\.\.)</tt> --
/// "expected
/// expression".  Crane ships `failwith`, and nothing exercises it.

#include <crane_itree.h>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>

/// Implementation of `NAxiomsSig` by `nat`
struct Nat {};

struct ErrorFailwith {
  static uint64_t safe_div(uint64_t a, uint64_t b);
  static uint64_t result();
};
