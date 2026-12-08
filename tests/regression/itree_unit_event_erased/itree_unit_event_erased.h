#pragma once
/// @file
/// Regression, found moving qedb's driver into Rocq: an event family's
/// constructor was taken for a pure value, so a nullary event answering `unit`
/// in tail position of a `void` function was dropped (`void tick() {}`), and a
/// nullary `bool` event whose result was bound and ignored was dropped with its
/// binding. An event's text is the C++ performing it, so it is now kept as a
/// statement: `tick` performs `probe()` once, `ask` performs `probe_bool()`
/// once.

#include <probe_itree_unit_event_erased.h>

struct ItreeUnitEventErased {
  static void tick();
  static void ask();
};
