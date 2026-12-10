#include <bake_gmp_literal_header.h>

#include <cassert>

int main() {
  assert(!BakeGmpLiteralHeader::k);
  assert(BakeGmpLiteralHeader::t == 2);
  return 0;
}
