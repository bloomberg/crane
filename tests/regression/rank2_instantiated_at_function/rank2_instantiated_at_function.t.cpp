#include <rank2_instantiated_at_function.h>

#include <cassert>

int main() {
  assert(Rank2InstantiatedAtFunction::t1 == 4u);
  assert(Rank2InstantiatedAtFunction::t2 == 14u);
  assert(Rank2InstantiatedAtFunction::t3 == 5u);
  assert(Rank2InstantiatedAtFunction::t4 == 6u);
  assert(Rank2InstantiatedAtFunction::t5 == 9u);
  assert(Rank2InstantiatedAtFunction::t6 == 8u);
  assert(Rank2InstantiatedAtFunction::t7 == 9u);
  assert(Rank2InstantiatedAtFunction::t8 == 16u);
  assert(Rank2InstantiatedAtFunction::t9 == 9u);
  assert(Rank2InstantiatedAtFunction::t10 == 8u);
  assert(Rank2InstantiatedAtFunction::t11 == 9u);
  assert(Rank2InstantiatedAtFunction::t12 == 9u);
  return 0;
}
