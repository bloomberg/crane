// Regression (Ephyra round 37): ITree.map over a mapped effect operation.
#include <itree_map_effect_operation.h>

#include <cassert>
#include <cstdlib>
#include <iostream>

int main() {
  unsetenv("CRANE_ITREE_MAP_EFFECT_OPERATION");
  assert(ITreeMapEffectOperation::is_set("CRANE_ITREE_MAP_EFFECT_OPERATION") == 0);
  assert(ITreeMapEffectOperation::set_then_check("CRANE_ITREE_MAP_EFFECT_OPERATION") == 1);
  assert(ITreeMapEffectOperation::is_set("CRANE_ITREE_MAP_EFFECT_OPERATION") == 1);
  std::cout << "itree_map_effect_operation: ok" << std::endl;
  return 0;
}
