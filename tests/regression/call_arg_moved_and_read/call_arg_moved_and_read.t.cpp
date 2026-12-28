#include <call_arg_moved_and_read.h>

#include <cassert>

int main() {
  assert(CallArgMovedAndRead::t == 15u);
  return 0;
}
