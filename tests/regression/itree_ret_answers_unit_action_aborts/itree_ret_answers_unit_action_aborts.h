#pragma once
/// @file
/// With the ITree library's notation `Ret`, `go (RetF m)`, an action answers an
/// action that answers `unit`. `m` is held suspended and returned, not
/// performed where it is built. Next to `itree_ret_answers_action`, whose inner
/// action answers a `nat`. Found by cranefuzz round 58 (hand probe after
/// FZ_EFFX). Expected: runs; `t` prints "aa" and answers 1.

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <variant>

struct ItreeRetAnswersUnitActionAborts {
  static crane::fn<void(std::monostate)> mk(uint64_t _x);
  static uint64_t t();
};
