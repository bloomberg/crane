// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <if_both_branches_return.h>

#include <iostream>

int main() {
  IfBothBranchesReturn::both_nothing(true);
  IfBothBranchesReturn::both_nothing(false);
  IfBothBranchesReturn::then_nothing(true);
  IfBothBranchesReturn::nested(true, false);
  IfBothBranchesReturn::on_call(true);
  IfBothBranchesReturn::on_call(false);
  std::cout << "ok\n";
  return 0;
}
