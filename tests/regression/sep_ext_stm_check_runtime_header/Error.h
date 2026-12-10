#pragma once
/// @file
/// Runtime errors: the `Err` exception type and `failwith`, which throws it in
/// an `itree` and extracts to a thrown `std::runtime_error`.

#include <string>
#include <string_view>
#include <utility>

namespace Error {
/// The payload of a runtime failure: its message.
struct Err {
  // DATA
  std::string x;

  // ACCESSORS
  Err clone() const { return {x}; }

  // CREATORS
  static Err error(std::string x) { return {std::move(x)}; }
};
} // namespace Error
