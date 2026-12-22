#pragma once
/// @file
/// A local function answering `itree E unit`, lifted out of `t` as a member of
/// its own: a plain function, no specialization of a template, whose `void`
/// body returns no value. Expected: `t` prints "xxy".

#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>

struct LocalEffectFunctionSpecialization {
  static std::string ys(uint64_t n);

  static void t_crane_act(const uint64_t n) { std::cout << ys(n); }

  static uint64_t t();
};
