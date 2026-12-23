#pragma once
/// @file
/// A local function answering `itree E unit`, lifted out of `t` as a member of
/// its own: a plain function, no specialization of a template, whose `void`
/// body returns no value. Expected: `t` prints "xxy".

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>
#include <variant>

struct LocalEffectFunctionSpecialization {
  static std::string ys(uint64_t n);
  static uint64_t t();
};
