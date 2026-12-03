#pragma once
/// @file

#include "obj.h"
#include <utility>

/// `unit` is a singleton datatype with sole inhabitant `tt`.
enum class Unit { TT };
/// `bool_` is the datatype of the boolean values `true` and `false`.
enum class Bool_ { TRUE_, FALSE_ };

struct DependentReturnUnitProbe {
  static crane::obj dep(Bool_ b);
  static inline const Unit sample_unit = []() {
    crane::any_cast<Unit>(dep(Bool_::TRUE_));
    return Unit::TT;
  }();
  static inline const Bool_ sample_bool =
      crane::any_cast<Bool_>(dep(Bool_::FALSE_));
};
