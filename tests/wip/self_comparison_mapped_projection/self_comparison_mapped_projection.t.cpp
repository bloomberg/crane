#include <self_comparison_mapped_projection.h>

#include <iostream>

int main() {
  std::cout << SelfComparisonMappedProjection::t << " " << SelfComparisonMappedProjection::u(std::make_pair(UINT64_C(3), UINT64_C(4))) << std::endl;
  return (SelfComparisonMappedProjection::t == 16 && SelfComparisonMappedProjection::u(std::make_pair(UINT64_C(3), UINT64_C(4))) == 1) ? 0 : 1;
}
