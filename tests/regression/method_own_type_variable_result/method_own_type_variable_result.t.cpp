#include <method_own_type_variable_result.h>

#include <cassert>

int main() {
  assert(MethodOwnTypeVariableResult::t1 == 5u);
  assert(MethodOwnTypeVariableResult::t2 == 8u);
  assert(MethodOwnTypeVariableResult::t3 == 4u);
  assert(MethodOwnTypeVariableResult::t4 == 1u);
  assert(MethodOwnTypeVariableResult::t5 == false);
  assert(MethodOwnTypeVariableResult::t6 == 7u);
  assert(MethodOwnTypeVariableResult::t7 == 1u);
  assert(MethodOwnTypeVariableResult::t8 == 7u);
  assert(MethodOwnTypeVariableResult::t9 == 7u);
  return 0;
}
