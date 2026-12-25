#include "SeparateNullaryActionCalledTwice.h"
#include <iostream>

namespace SeparateNullaryActionCalledTwice {
void SeparateNullaryActionCalledTwice::p() { std::cout << "x"; }

uint64_t SeparateNullaryActionCalledTwice::t() {
  p();
  return 1;
}
} // namespace SeparateNullaryActionCalledTwice
