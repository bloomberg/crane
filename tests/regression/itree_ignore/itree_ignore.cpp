#include "itree_ignore.h"

uint64_t ItreeIgnore::t() {
  static_cast<void>([]() {
    std::cout << "x";
    return UINT64_C(1);
  }());
  return 2;
}
