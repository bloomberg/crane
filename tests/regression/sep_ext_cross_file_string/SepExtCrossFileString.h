#pragma once
/// @file

#include "Datatypes.h"
#include "String_.h"

namespace SepExtCrossFileString {
struct ShowNat {
  using t = Datatypes::Nat;
  static String::String show(const Datatypes::Nat &n);
};
} // namespace SepExtCrossFileString
