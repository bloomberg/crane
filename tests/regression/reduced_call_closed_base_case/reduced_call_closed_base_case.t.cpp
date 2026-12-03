#include <reduced_call_closed_base_case.h>
#include <iostream>
int main() {
  std::cout << ReducedCallClosedBaseCase::t << "\n";
  return ReducedCallClosedBaseCase::t == 3 ? 0 : 1;
}
