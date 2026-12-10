#include "SepExtInstanceMethodCall.h"

#include <cassert>

int main() {
  assert(SepExtInstanceMethodCall::SepMon::r() == 1u);
  return 0;
}
