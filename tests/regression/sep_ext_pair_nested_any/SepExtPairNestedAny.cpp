#include "SepExtPairNestedAny.h"

#include "Datatypes.h"
#include "Specif.h"

namespace SepExtPairNestedAny {
const bool use_it = []() -> bool {
  auto [_, b] = produce;
  return b;
}();
} // namespace SepExtPairNestedAny
