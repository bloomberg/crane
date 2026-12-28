#include <continuation_copied_frame.h>

#include <cassert>

int main() {
  assert(ContinuationCopiedFrame::t(2000) == 15u);
  return 0;
}
