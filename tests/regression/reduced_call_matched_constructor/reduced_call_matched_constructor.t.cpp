#include <reduced_call_matched_constructor.h>
#include <iostream>
int main() {
  std::cout << ReducedCallMatchedConstructor::t << "\n";
  return ReducedCallMatchedConstructor::t == 110 ? 0 : 1;
}
