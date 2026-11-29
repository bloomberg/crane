#include "if_both_branches_return.h"

void IfBothBranchesReturn::both_nothing(bool) {}

void IfBothBranchesReturn::then_nothing(bool b) {
  if (b) {
    return;
  } else {
    std::cout << std::string("no") << '\n';
  }
}

void IfBothBranchesReturn::nested(bool b, bool) {
  if (b) {
    return;
  } else {
    std::cout << std::string("no") << '\n';
  }
}

bool IfBothBranchesReturn::flip(bool b) {
  if (b) {
    return false;
  } else {
    return true;
  }
}

void IfBothBranchesReturn::on_call(bool b) { flip(b); }
