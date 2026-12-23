#pragma once
/// @file
/// An argument of a polymorphic function is a match whose branches answer
/// actions answering `unit`. The lambda the match becomes answers the type the
/// function is used at. Found by cranefuzz round 59 (FZ_EFFX). Expected: `t`
/// prints "b" and answers 1.

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <memory>
#include <optional>
#include <type_traits>
#include <variant>

struct MatchAnsweringUnitActionArgument {
  template <typename A, typename F, typename G>
    requires std::is_invocable_r_v<std::optional<A>, F &>
  static A orelse(F &&m, G &&k) {
    std::optional<A> o = m();
    if (o.has_value()) {
      const A &x = *o;
      return x;
    }
    return k();
  }

  static void f(uint64_t n);
  static uint64_t t();
};
