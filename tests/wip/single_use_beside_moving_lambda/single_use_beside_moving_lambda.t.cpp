// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include "single_use_beside_moving_lambda.h"

#include <iostream>

int main() {
  // obs_list [true; true; true] = 57, then one per true cell.
  if (SingleUseBesideMovingLambda::count(0) != 60 ||
      SingleUseBesideMovingLambda::count(7) != 53) {
    std::cout << "single_use_beside_moving_lambda: wrong count" << std::endl;
    return 1;
  }
  std::cout << "All single_use_beside_moving_lambda tests passed!" << std::endl;
  return 0;
}
