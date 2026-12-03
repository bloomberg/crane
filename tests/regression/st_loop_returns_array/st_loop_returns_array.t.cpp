#include <st_loop_returns_array.h>
#include <iostream>
int main() {
  std::cout << STLoopReturnsArray::t << "\n";
  return STLoopReturnsArray::t == 3 ? 0 : 1;
}
