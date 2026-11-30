#pragma once
/// @file

#include "fn.h"
#include <utility>

enum class Bool0;

struct Datatypes {
  static Bool0 negb(Bool0 b);
};

/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool0 { TRUE_, FALSE_ };

struct RecordFunctionFieldStdlibProbe {
  struct endo {
    crane::fn<Bool0(Bool0)> run;
  };

  static inline const endo e = endo{Datatypes::negb};
  static inline const Bool0 sample = e.run(Bool0::TRUE_);
};
