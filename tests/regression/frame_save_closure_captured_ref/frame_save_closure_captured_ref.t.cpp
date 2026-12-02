#include <frame_save_closure_captured_ref.h>

#include <iostream>

int main() {
  std::cout << FrameSaveClosureCapturedRef::t << std::endl;
  return FrameSaveClosureCapturedRef::t == 4 ? 0 : 1;
}
