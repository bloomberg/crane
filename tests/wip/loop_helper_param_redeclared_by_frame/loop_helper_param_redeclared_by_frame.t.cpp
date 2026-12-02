#include <loop_helper_param_redeclared_by_frame.h>

#include <iostream>

int main() {
  std::cout << LoopHelperParamRedeclaredByFrame::t << std::endl;
  return LoopHelperParamRedeclaredByFrame::t == 79 ? 0 : 1;
}
