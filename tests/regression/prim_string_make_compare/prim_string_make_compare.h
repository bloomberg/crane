#pragma once
/// @file
/// Found by Ephyra (round 19). <tt>PrimString\.make</tt> and
/// <tt>PrimString\.compare</tt>
/// under <tt>Mapping\.Std</tt>, which maps Rocq's primitive `string` to
/// `std::string`.
///
/// Expected: `make 3 0` is three NUL bytes (its length is 3) and
/// `compare "ab" "b"` is `Lt`; the program prints `1 1 1 1 1 1`.
///
/// Fixed: the C++ threw at static initialisation: "unrealized axiom:
/// Corelib.Strings.PrimString.make" (and `compare`). <tt>Mapping\.Std</tt>
/// mapped
/// only `length`, `cat`, `get` and `sub`; `make`, `compare` and
/// `max_length` are now mapped too (<tt>Mapping\.BDE</tt> likewise), with
/// Rocq's
/// semantics: `make` clamps the length to `max_length` and the character
/// to its low byte, `compare` is lexicographic on unsigned bytes.  Also on
/// main (legacy <tt>Mapping\.Std</tt>).  The other cases check each of these
/// against Rocq (`Eval` below: all `true`).

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>

enum class Comparison;
enum class Comparison { EQ, LT, GT };

struct PrimStringMakeCompare {
  static inline const std::string nuls = std::string(
      static_cast<std::size_t>(std::min<int64_t>(INT64_C(3), 16777211)),
      static_cast<char>(INT64_C(0)));
  static inline const bool nul_length =
      static_cast<int64_t>(std::string_view{nuls}.size()) == INT64_C(3);
  static inline const bool cmp_lt = []() {
    switch (static_cast<Comparison>(
                ((std::string_view{std::string_view("ab")}) <
                 (std::string_view{std::string_view("b")})) +
                2 * ((std::string_view{std::string_view("ab")}) >
                     (std::string_view{std::string_view("b")})))) {
    case Comparison::LT: {
      return true;
    }
    default: {
      return false;
    }
    }
  }();
  /// `make` clamps its length to `max_length` and its character to the
  /// low byte: `make (max_length + 5) 300` is `max_length` bytes of 44.
  static inline const bool max_length_value =
      INT64_C(16777211) == INT64_C(16777211);
  static inline const bool make_clamped = []() {
    std::string s(static_cast<std::size_t>(std::min<int64_t>(
        static_cast<int64_t>((static_cast<uint64_t>(INT64_C(16777211)) + 5) &
                             UINT64_C(9223372036854775807)),
        16777211)),
                  static_cast<char>(INT64_C(300)));
    return (
        (static_cast<int64_t>(std::string_view{s}.size()) == 16777211) &&
        (static_cast<int64_t>(
             7uz < std::string_view{s}.size() ? static_cast<unsigned char>(
                                                    std::string_view{s}[7uz])
                                              : 0) ==
         INT64_C(44)));
  }();
  /// `compare` reads bytes unsigned: a byte of 200 is above `"a"`; a proper
  /// prefix is below; equal strings are `Eq`.
  static inline const bool cmp_high_gt = []() {
    switch (
        static_cast<Comparison>((
            (std::string_view{std::string(static_cast<std::size_t>(
                 std::min<int64_t>(INT64_C(1), 16777211)),
                                          static_cast<char>(INT64_C(200)))}) <
            (std::string_view{std::string_view("a")})) +
                                2 * ((std::string_view{std::string(
                                          static_cast<std::size_t>(
                                              std::min<int64_t>(INT64_C(1),
                                                                16777211)),
                                          static_cast<char>(INT64_C(200)))}) >
                                     (std::string_view{std::string_view("a")})))) {
    case Comparison::GT: {
      return true;
    }
    default: {
      return false;
    }
    }
  }();
  static inline const bool cmp_prefix = []() {
    switch (static_cast<Comparison>(
                ((std::string_view{std::string_view("abc")}) <
                 (std::string_view{std::string_view("ab")})) +
                2 * ((std::string_view{std::string_view("abc")}) >
                     (std::string_view{std::string_view("ab")})))) {
    case Comparison::GT: {
      switch (static_cast<Comparison>(
                  ((std::string_view{std::string_view("ab")}) <
                   (std::string_view{std::string_view("ab")})) +
                  2 * ((std::string_view{std::string_view("ab")}) >
                       (std::string_view{std::string_view("ab")})))) {
      case Comparison::EQ: {
        return true;
      }
      default: {
        return false;
      }
      }
      break;
    }
    default: {
      return false;
    }
    }
  }();
};
