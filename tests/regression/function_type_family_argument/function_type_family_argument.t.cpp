#include <function_type_family_argument.h>

#include <cassert>

int main() {
  assert(FunctionTypeFamilyArgument::t1 == 14u);
  assert(FunctionTypeFamilyArgument::t2 == 1u);
  assert(FunctionTypeFamilyArgument::t3 == 68u);
  assert(FunctionTypeFamilyArgument::t4 == 6u);
  assert(FunctionTypeFamilyArgument::t5 == 113u);
  assert(FunctionTypeFamilyArgument::t6 == 21u);
  return 0;
}
