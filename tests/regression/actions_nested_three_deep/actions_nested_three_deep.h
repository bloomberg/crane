#pragma once
/// @file
/// Actions answering actions answering actions: each is a function of nothing,
/// `crane::fn<crane::fn<crane::fn<uint64_t()>()>()>`, and none is merged with
/// the next. In `t_choice` the two branches of a conditional are such actions,
/// two closures of no common type. Found by cranefuzz (FZ_EFFX). Expected: `t`
/// prints nothing and answers 2, `t_choice` prints nothing and answers 5 at
/// `true` and 6 at `false`.

#include "fn.h"
#include <cstdint>

struct ActionsNestedThreeDeep {
  template <typename A> static A pick(bool c, A x, A y) {
    if (c) {
      return x;
    }
    return y;
  }

  static uint64_t t();
  static uint64_t t_choice(bool c);
};
