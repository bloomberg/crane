#pragma once
/// @file

#include "Num.h"
#include "NumOps.h"

namespace NumDec {
/// A function on `num` in a file whose name begins with the type's, as
/// `ZArith_dec` does with `Z`: by name it is a "wrapper" of `num`, but under
/// separate extraction it must stay in its own file -- as a method of `num`
/// it would land in Num.h, naming <tt>NumOps\.two</tt>, and NumOps.h includes
/// Num.h.
bool num_le_two(const Num::Num &a);
} // namespace NumDec
