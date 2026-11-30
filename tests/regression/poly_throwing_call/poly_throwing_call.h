#pragma once
/// @file
/// A polymorphic definition that only throws and takes no value
/// arguments.  It is emitted as a zero-parameter function template, so a
/// use must call it: `out_of_fuel<uint64_t>()`.  It printed the template
/// without the call, `return out_of_fuel<uint64_t>;`, which does not
/// compile.

#include <cstdint>
#include <numeric>
#include <stdexcept>
#include <string>
#include <string_view>

/// Implementation of `NAxiomsSig` by `nat`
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
