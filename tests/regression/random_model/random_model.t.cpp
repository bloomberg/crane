// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// The model of randomness against <random>: what a program answers was
// computed in Rocq, by its own Mersenne Twister.
#include <random_model.h>

#include <cstdint>
#include <iostream>

int main() {
  int testStatus = 0;
  if (Scripts::seed_count == 0) {
    ++testStatus;
  }
  for (uint64_t i = 0; i < Scripts::seed_count; ++i) {
    if (const auto differs = Scripts::replay(i)) {
      std::cout << "seed " << i << ": the answer numbered " << *differs
                << " is not the model's" << std::endl;
      ++testStatus;
    }
  }
  std::cout << (testStatus ? "FAIL" : "PASS") << ": random_model\n";
  return testStatus;
}
