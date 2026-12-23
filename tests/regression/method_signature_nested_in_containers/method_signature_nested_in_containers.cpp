#include "method_signature_nested_in_containers.h"

uint64_t MethodSignatureNestedInContainers::h2(
    const MethodSignatureNestedInContainers::d<
        MethodSignatureNestedInContainers::d<uint64_t>> &t) {
  return t.hd(d<uint64_t>::nil()).hd(UINT64_C(0));
}
