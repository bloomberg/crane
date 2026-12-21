// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// The model of a network against real sockets: each script's answers were
// computed in Rocq, and are compared with what the sockets answer.
#include <net_model.h>

#include <cstdint>
#include <iostream>

int main() {
  int testStatus = 0;
  if (Scripts::script_count == 0) {
    ++testStatus;
  }
  for (uint64_t i = 0; i < Scripts::script_count; ++i) {
    if (const auto differs = Scripts::replay(i)) {
      std::cout << "script " << i << ": the answer numbered " << *differs
                << " is not the model's" << std::endl;
      ++testStatus;
    }
  }
  std::cout << (testStatus ? "FAIL" : "PASS") << ": net_model\n";
  return testStatus;
}
