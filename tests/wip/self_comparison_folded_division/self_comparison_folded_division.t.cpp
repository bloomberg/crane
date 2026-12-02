#include <self_comparison_folded_division.h>
#include <iostream>
int main() {
  std::cout << SelfComparisonFoldedDivision::t << "\n";
  return SelfComparisonFoldedDivision::t == 4 ? 0 : 1;
}
