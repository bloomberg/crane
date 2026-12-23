#pragma once
/// @file
/// An action answers another action through `Ret` as the ITree library defines
/// it, `go (RetF m)`: `RetF` is read at the type of the slot that holds it, so
/// `m` is held suspended, not performed where it is built. `t` runs the
/// answered action twice and prints "maa", answering 6; `t_both` gets an action
/// back inside a pair and prints "z", answering 6.

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <type_traits>
#include <utility>

struct ItreeRetAnswersAction {
  static crane::fn<uint64_t()> mk(uint64_t n);
  static uint64_t t();

  template <typename A, typename B, typename F, typename G>
    requires std::is_invocable_r_v<A, F &> && std::is_invocable_r_v<B, G &>
  static std::pair<A, B> both(F &&m, G &&k) {
    A x = m();
    return std::make_pair(std::move(x), k());
  }

  static uint64_t t_both();
};
