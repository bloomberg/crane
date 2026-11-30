#pragma once
/// @file

#include "obj.h"
#include <utility>

enum class Unit;
enum class Bool0;
/// unit is a singleton datatype with sole inhabitant `tt`
enum class Unit { TT };
/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool0 { TRUE_, FALSE_ };

struct DependentReturnUnitProbe {
  static crane::obj dep(Bool0 b);
  static inline const Unit sample_unit = []() {
    crane::any_cast<Unit>(dep(Bool0::TRUE_));
    return Unit::TT;
  }();
  static inline const Bool0 sample_bool =
      crane::any_cast<Bool0>(dep(Bool0::FALSE_));
};
