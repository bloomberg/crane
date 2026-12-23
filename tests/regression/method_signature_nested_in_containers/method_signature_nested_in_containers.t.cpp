#include <method_signature_nested_in_containers.h>

#include <cassert>

int main() {
  assert(MethodSignatureNestedInContainers::t1 == 4u);
  assert(MethodSignatureNestedInContainers::t2 == 5u);
  assert(MethodSignatureNestedInContainers::t3 == 10u);
  return 0;
}
