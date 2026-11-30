#pragma once
/// @file
/// Boundary regression for checked string / string-view indexing.
///
/// Rocq's <tt>PrimString\.get</tt> is total: `get_spec` gives
/// `get s i = nth (to_nat i) s 0`, so an out-of-range index yields the null
/// char rather than undefined behavior. The extraction must reproduce that
/// (a bounds check), never an unchecked `operator[]`. Covers security-scan
/// findings 21 (PrimString.get) and 23 (StringView.sv_get) for the std flavor.

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

struct StringGetBounds {
  static inline const std::string s = "abc";
  /// In-bounds access returns the expected character.
  static inline const int64_t first = static_cast<int64_t>(
      0uz < std::string_view{s}.size() ? static_cast<unsigned char>(
                                             std::string_view{s}[0uz])
                                       : 0);
  /// Out-of-range access returns the null char (Rocq semantics), not an
  /// out-of-bounds read.
  static inline const int64_t oob = static_cast<int64_t>(
      100uz < std::string_view{s}.size() ? static_cast<unsigned char>(
                                               std::string_view{s}[100uz])
                                         : 0);
  static inline const std::basic_string_view<char> sv = {s.data(), s.size()};
  /// Same contract for string views.
  static inline const int64_t sv_first = (true &&
                                          INT64_C(0) <
                                          static_cast<int64_t>(sv.length())
                                              ? static_cast<int64_t>(
                                                    static_cast<unsigned char>(
                                                        sv[INT64_C(0)]))
                                              : 0);
  static inline const int64_t sv_oob = (true &&
                                        INT64_C(100) <
                                        static_cast<int64_t>(sv.length())
                                            ? static_cast<int64_t>(
                                                  static_cast<unsigned char>(
                                                      sv[INT64_C(100)]))
                                            : 0);
};
