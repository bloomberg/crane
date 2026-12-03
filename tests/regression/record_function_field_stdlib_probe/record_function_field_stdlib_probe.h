#pragma once
/// @file

#include "fn.h"
#include <utility>

enum class Bool_;

struct Datatypes {
  static Bool_ negb(Bool_ b);
};

/// `bool_` is the datatype of the boolean values `true` and `false`.
enum class Bool_ { TRUE_, FALSE_ };

struct RecordFunctionFieldStdlibProbe {
  struct endo {
    crane::fn<Bool_(Bool_)> run;
  };

  static inline const endo e = endo{Datatypes::negb};
  static inline const Bool_ sample = e.run(Bool_::TRUE_);
};
