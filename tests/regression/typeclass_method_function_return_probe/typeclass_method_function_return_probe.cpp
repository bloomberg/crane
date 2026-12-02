#include "typeclass_method_function_return_probe.h"

Bool_ TypeclassMethodFunctionReturnProbe::partial(Bool_ x) {
  return boolFactory::make(Bool_::TRUE_, x);
}
