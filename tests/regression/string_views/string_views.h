#pragma once
/// @file
/// Strings as a typed mapping with a `std::string_view` read view, from
/// <tt>Mapping\.Std</tt>:
///
/// - `size_of` only calls `length`: `std::string_view`.
/// - `describe` passes `name` to `length`, `sub` and `cat`: `cat` reads
/// canonically (it is `+`), so `name` is `const std::string&` and is
/// viewed where `length` and `sub` read it; `greeting` is kept.
/// - `c_size` passes its string to `c_length`, a test-only operation that
/// needs a NUL-terminated string (`ReadCanonical`, `c_str()`):
/// `const std::string&`.
/// - `nonempty_or` observes its string and returns it: the canonical
/// string, never a view.
/// - `first_two` returns `prefix`, a test-only operation whose result is
/// a view borrowed from its argument (`ReturnBorrowed ReadViewBorrow`):
/// the view escapes as the function's `string` result, so it is
/// materialised as a `std::string`.  `prefix_size` passes the same
/// borrowed view straight to `length`, within its owner's lifetime: no
/// copy; nor does `joined_prefix_size`, whose view is borrowed from a
/// temporary `cat` result, which lives to the end of the full
/// expression that reads the view.
/// - `outer -> size_of`: a temporary `cat` result is passed to `size_of`
/// as a view of the temporary, which lives to the end of the call's
/// full expression; `outer` itself passes `s` to `cat`, so it takes the
/// canonical string and views it for `size_of`.
/// - `literal_size`, `literal_length`, `literal_prefix_size`: a string
/// literal read as a view is the view of the literal
/// (`std::string_view("hello")`), no `std::string` made for it;
/// `nul_size`, `nul_length`: one holding a NUL is constructed with its
/// length, as is the `std::string` of `with_nul`.
/// - A string declared `Write` by an operation mapping is refused: a Rocq
/// string is a read-only value.

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <string>
#include <string_view>

struct StringViews {
  static int64_t size_of(std::string_view x0_);
  static std::string describe(const std::string &name, std::string greeting);
  static int64_t initial(std::string_view s);
  static int64_t c_size(const std::string &x0_);
  static std::string nonempty_or(std::string s, std::string fallback);
  static std::string first_two(std::string_view s);
  static int64_t prefix_size(std::string_view s);
  /// A view borrowed from a temporary, read within the full expression
  /// that holds the temporary.
  static int64_t joined_prefix_size(const std::string &a, const std::string &b);
  static int64_t outer(const std::string &s);
  /// String literals read as views: the view of the literal itself, with
  /// no `std::string` made for it; one holding a NUL carries its length.
  static inline const int64_t literal_size =
      size_of(std::string_view{std::string_view("hello")});
  static inline const int64_t literal_length =
      static_cast<int64_t>(std::string_view{std::string_view("abc")}.size());
  static inline const int64_t literal_prefix_size =
      static_cast<int64_t>((std::string_view{std::string_view("crane")}).substr(
                                0, INT64_C(3))
                               .size());
  static inline const std::string with_nul = std::string("a\000b", 3);
  static inline const int64_t nul_size =
      size_of(std::string_view{std::string_view("a\000b", 3)});
  static inline const int64_t nul_length = static_cast<int64_t>(
      std::string_view{std::string_view("a\000b", 3)}.size());
};
