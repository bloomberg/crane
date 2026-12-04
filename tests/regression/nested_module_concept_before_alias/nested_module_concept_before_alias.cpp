#include "nested_module_concept_before_alias.h"

bool NestedModuleConceptBeforeAlias::Inner::bool_dec(bool x, bool y) {
  if (x) {
    return y;
  }
  return !y;
}
