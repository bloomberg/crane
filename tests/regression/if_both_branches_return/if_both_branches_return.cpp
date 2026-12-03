#include "if_both_branches_return.h"

void IfBothBranchesReturn::both_nothing(bool) {}

void IfBothBranchesReturn::then_nothing(bool b) {
  if (b) {
    return;
  }
  std::cout << "no" << '\n';
}

void IfBothBranchesReturn::nested(bool b, bool) {
  if (b) {
    return;
  }
  std::cout << "no" << '\n';
}

bool IfBothBranchesReturn::flip(bool b) { return !b; }

void IfBothBranchesReturn::on_call(bool) {}
