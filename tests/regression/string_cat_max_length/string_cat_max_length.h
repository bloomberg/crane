#pragma once
/// @file
/// Found by Ephyra (round 20). <tt>PrimString\.cat</tt> past `max_length`.
///
/// Rocq's `cat` is total: its result is truncated to
/// <tt>PrimString\.max_length</tt> (16777211) bytes. Doubling "a" 24 times
/// (2^24 = 16777216 bytes) and then prepending "xyz" both reach the bound.
///
/// Expected: `big_clamped = true` and `clamped = true`.
///
/// Fixed: both were `false`: <tt>Mapping\.Std</tt> spelled `cat` as `a + b`,
/// which
/// does not clamp (lengths 16777216 and 16777219).  `cat` is now
/// `crane::string_capped(a + b)`, which cuts the result to `max_length`
/// and moves the temporary through, so a chain still appends to one
/// buffer; cutting each link equals Rocq's cut at each `cat`.
/// <tt>Mapping\.BDE</tt>
/// likewise.  Also on main.

#include <cstdint>
#include <string>
#include <string_view>

struct StringCatMaxLength {
  static std::string double_(uint64_t n, std::string s);
  static inline const std::string big = double_(UINT64_C(24), "a");
  static inline const std::string joined =
      (std::string("xyz") + big).substr(0, 16777211);
  static inline const bool clamped =
      static_cast<int64_t>(std::string_view{joined}.size()) == 16777211;
  static inline const bool big_clamped =
      static_cast<int64_t>(std::string_view{big}.size()) == 16777211;
};
