#include <curried_action_unannotated_any_cast.h>
#include <cassert>
#include <iostream>
int main() {
  assert(CurriedActionUnannotatedAnyCast::result == Bool_::TRUE_);
  std::cout << "All curried_action_unannotated_any_cast tests passed!" << std::endl;
  return 0;
}
