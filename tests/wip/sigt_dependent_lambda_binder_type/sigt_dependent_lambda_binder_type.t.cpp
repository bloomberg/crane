#include <sigt_dependent_lambda_binder_type.h>
#include <cassert>
#include <iostream>
int main() {
  assert(SigtDependentLambdaBinderType::result == Bool_::TRUE_);
  std::cout << "All sigt_dependent_lambda_binder_type tests passed!" << std::endl;
  return 0;
}
