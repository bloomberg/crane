#pragma once

#include <cstdint>
#include <numeric>
#include <stdexcept>
#include <string>
#include <string_view>

struct Nat {};

struct PolyThrowingCall {
  template <typename T1> static T1 out_of_fuel() {
    return [&]() -> T1 {
      throw std::runtime_error(std::string("out of fuel"));
    }();
  }

  static uint64_t count(uint64_t fuel, uint64_t n);
  static bool flag(uint64_t fuel);
  static uint64_t ok();
  static bool flag_ok();
};
