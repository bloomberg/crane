#include "big_param_by_value.h"

Tree chain(uint64_t n) {
  if (n == 0) {
    return Tree::leaf();
  }
  uint64_t k = n - 1;
  return Tree::n2(chain(k), Tree::leaf());
}

uint64_t count(uint64_t n) {
  return chain(n).walk(List<uint64_t>::nil(), mk).length();
}
