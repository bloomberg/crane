#include <rank2_stored_function_called.h>

#include <cassert>

int main() {
  assert(Rank2StoredFunctionCalled::t1 == 24u);
  assert(Rank2StoredFunctionCalled::t2 == 24u);
  assert(Rank2StoredFunctionCalled::t3 == 42u);
  assert(Rank2StoredFunctionCalled::t4 == 24u);
  assert(Rank2StoredFunctionCalled::t5 == 12u);
  assert(Rank2StoredFunctionCalled::t6 == 24u);
  assert(Rank2StoredFunctionCalled::t7 == 4u);
  assert(Rank2StoredFunctionCalled::t8 == 4u);
  return 0;
}
