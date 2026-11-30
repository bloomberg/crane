#pragma once
/// @file

#include <variant>

#include "Num.h"

namespace NumOps {
bool leb(const Num::Num &a, const Num::Num &b);
[[gnu::used]] inline const Num::Num two =
    Num::Num::succ(Num::Num::succ(Num::Num::zero()));
} // namespace NumOps
