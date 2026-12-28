#include <wide_frame_inline_stack.h>

#include <cassert>

int main() {
  assert(WideFrameInlineStack::t(6) == 7u);
  return 0;
}
