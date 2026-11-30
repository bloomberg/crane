// Copyright 2025 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <stm_universe.h>

#include <functional>
#include <iostream>
#include <memory>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// ============================================================================
//                     STANDARD BDE ASSERT TEST FUNCTION
// ----------------------------------------------------------------------------

namespace {

int testStatus = 0;

void aSsErT(bool condition, const char *message, int line) {
  if (condition) {
    std::cout << "Error " __FILE__ "(" << line << "): " << message
              << "    (failed)" << std::endl;

    if (0 <= testStatus && testStatus <= 100) {
      ++testStatus;
    }
  }
}

} // namespace

#define ASSERT(X) aSsErT(!(X), #X, __LINE__);

int main() {
  ASSERT(StmUniverse::basic_read(4) == 4);
  ASSERT(StmUniverse::basic_write(5) == 5);
  ASSERT(StmUniverse::increment(4) == 5);
  ASSERT(StmUniverse::write_read(6) == 6);
  ASSERT(StmUniverse::io_queue_roundtrip(7, 8) == 7);
  if (testStatus == 0) {
    std::cout << "All stm_universe tests passed!" << std::endl;
  }
  return testStatus;
}
