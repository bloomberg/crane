#pragma once
/// @file
/// A local fixpoint answers an action answering an action answering a `nat`,
/// `itree ioE (itree ioE (itree ioE nat))`: its body returns at its own
/// codomain, though the event type that names is written nowhere in C++. Under
/// `CRANE_CHECK_IR` this failed, the body taken to return the enclosing
/// function's `nat`. Found by cranefuzz (FZ_EFFX). `t` answers 2.

#include "fn.h"
#include <cstdint>

struct NestedActionResultTypedFitIr {
  static uint64_t t();
};
