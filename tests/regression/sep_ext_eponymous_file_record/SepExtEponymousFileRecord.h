#pragma once
/// @file

#include <utility>

#include "CFG.h"

namespace SepExtEponymousFileRecord {
std::pair<bool, bool> use_it(const CFG::cfg<bool> &c);
} // namespace SepExtEponymousFileRecord
