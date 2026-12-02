#include <reduced_call_let_argument_grouping.h>
#include <iostream>
int main() {
  std::cout << ReducedCallLetArgumentGrouping::t << "\n";
  return ReducedCallLetArgumentGrouping::t == 2 ? 0 : 1;
}
