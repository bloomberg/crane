#include <reduced_call_self_comparison.h>
#include <iostream>
int main() {
  std::cout << ReducedCallSelfComparison::t << "\n";
  return ReducedCallSelfComparison::t == 2 ? 0 : 1;
}
