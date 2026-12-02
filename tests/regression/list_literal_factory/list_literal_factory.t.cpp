#include <list_literal_factory.h>
#include <cassert>

int main() {
  // 1*1 + 2*2 + 3*3 + 4*4 + 5*5
  assert(ListLiteralFactory::long_weighted == 55);
  // the snoc list [1, 2, 3, 4] read in order
  assert(ListLiteralFactory::rseq_weighted == 30);
  assert(ListLiteralFactory::short_sum == 15);
  assert(ListLiteralFactory::var_sum(10) == 15);
  assert(ListLiteralFactory::nested_sum == 45);
  return 0;
}
