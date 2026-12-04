#include <nested_module_concept_before_alias.h>

#include <cassert>

int main() {
  using M = NestedModuleConceptBeforeAlias;
  assert(M::Inner::g);
  return 0;
}
